import CyclicMotion

/-! # Evaluation at a commuting tuple -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] {y : V}

namespace Motion
variable (m : Motion X y)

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

theorem eval_shift {D : End ℂ X} (d : m.Central D) (f : X →ₗ[ℂ] L) (x : X) :
    m.evaluation L (f.comp D) x = m.evaluation L f (D x) := by
  rw [m.evaluation_at,m.evaluation_at]
  exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.comp_apply,d]

end Motion

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Motion.eval_shift
#print axioms Rank41.Cyclic.Motion.local_eval
