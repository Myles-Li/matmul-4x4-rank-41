import SevenJoint

/-! # Evaluation on a commuting family of operators -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

variable {L : Submodule ℂ Mat4}

def evaluation (L : Submodule ℂ Mat4) : (X →ₗ[ℂ] L) →ₗ[ℂ] X →ₗ[ℂ] V where
  toFun f := ∑ i, ((atCol (axis i)).comp L.subtype).comp (f.comp (m.action.op i))
  map_add' f g := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.comp_apply,map_add,
      Finset.sum_add_distrib]
  map_smul' c f := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,map_smul,
      RingHom.id_apply,Finset.smul_sum]

theorem evaluation_at (f : X →ₗ[ℂ] L) (x : X) :
    m.evaluation L f x = ∑ i, (f (m.action.op i x)).val *ᵥ axis i := by
  change (∑ i, ((atCol (axis i)).comp L.subtype).comp (f.comp (m.action.op i))) x = _
  rw [LinearMap.sum_apply]
  rfl

theorem local_eval (f : X →ₗ[ℂ] L) {x : X} {z : V} (h : m.action.Eigen z x) :
    m.evaluation L f x = (f x).val *ᵥ z := by
  rw [m.evaluation_at]
  conv_rhs => rw [← coord_sum z,Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i,map_smul,Submodule.coe_smul,smul_mulVec,mulVec_smul]
  rfl

theorem on_subspace (f : X →ₗ[ℂ] L) {S : Submodule ℂ X} (h : m.action.Invariant S)
    (p : ∀ u ∈ S, f u = 0) (x : X) (n : x ∈ S) : m.evaluation L f x = 0 := by
  rw [m.evaluation_at]
  exact Finset.sum_eq_zero fun i _ => by rw [p _ (h _ _ n)]; exact zero_mulVec _

theorem first_order (f : X →ₗ[ℂ] L) {S : Submodule ℂ X} {x : X} {z : V}
    (h : ∀ i, m.action.op i x - z i • x ∈ S) (p : ∀ u ∈ S, f u = 0) :
    m.evaluation L f x = (f x).val *ᵥ z := by
  have k (i) : f (m.action.op i x) = z i • f x := by
    have t := p _ (h i)
    rwa [map_sub,map_smul,sub_eq_zero] at t
  rw [m.evaluation_at]
  conv_rhs => rw [← coord_sum z,Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [k,Submodule.coe_smul,smul_mulVec,mulVec_smul]
  rfl

end Model

end Rank41.Seven

#print axioms Rank41.Seven.Model.local_eval
#print axioms Rank41.Seven.Model.first_order
