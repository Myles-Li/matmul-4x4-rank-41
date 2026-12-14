import SevenPresentation

/-! # Evaluation on elementary linear maps -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

theorem scalar_one (l : X →ₗ[ℂ] ℂ) (x : X) (i : Fin 4) :
    l (m.action.op i x) = m.reduce (m.representative l x) i := by
  rw [← m.rep_trace,m.rep_central l]
  change m.trace (m.T (axis i) _) = _
  rw [m.trace_one,m.reduce_at]
  simp [axis]

theorem scalar_two (l : X →ₗ[ℂ] ℂ) (x : X) (i j : Fin 4) :
    l (m.action.op i (m.action.op j x)) = m.p (m.representative l x) (axis j) i := by
  rw [← m.rep_trace,m.rep_central l,m.rep_central l]
  change m.trace (m.T (axis i) (m.T (axis j) _)) = _
  rw [m.trace_two]
  simp [axis]

theorem eval_atom {L : Submodule ℂ Mat4} (l : X →ₗ[ℂ] ℂ) (M : L) (x : X) :
    m.evaluation L (l.smulRight M) x = M.val *ᵥ m.reduce (m.representative l x) := by
  rw [m.evaluation_at]
  conv_rhs => rw [← coord_sum (m.reduce _),Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smulRight_apply,m.scalar_one,Submodule.coe_smul,smul_mulVec,mulVec_smul]
  rfl

theorem eval_atom_at {L : Submodule ℂ Mat4} (l : X →ₗ[ℂ] ℂ) (M : L)
    (x : X) (a : V) :
    m.evaluation L (l.smulRight M) (m.T a x) = M.val *ᵥ m.p (m.representative l x) a := by
  rw [m.eval_atom,m.crosses (m.rep_central l),m.reduce_at,m.at_y]

theorem channel_eq (d l : X →ₗ[ℂ] ℂ) (x : X) :
    l (m.representative d x) = d (m.representative l x) := by
  obtain ⟨u,⟨a,h⟩,k⟩ := m.dual_lift (m.rep_central d) l
  have e := m.rep_unique a k
  rw [e,← k,h,m.rep_trace]

end Model

end Rank41.Seven

#print axioms Rank41.Seven.Model.eval_atom_at
#print axioms Rank41.Seven.Model.channel_eq
