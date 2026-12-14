import SevenBlocks

/-! # The remaining term factors through evaluation -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y}

namespace Presentation
variable (p : Presentation r m)

def remainder (x : X) : Target →ₗ[ℂ] Words 40 :=
  ∑ i : Fin 4, (p.s (axis i)).1.comp (LinearMap.applyₗ (m.action.op i x))

theorem remainder_at (x : X) (g : Target) :
    p.remainder x g = ∑ i : Fin 4, (p.s (axis i)).1 (g (m.action.op i x)) := by
  rw [remainder,LinearMap.sum_apply];rfl

theorem swap_entry (m : Model C y) (q : X) (i j : Fin 4) :
    m.p q (axis i) j = m.p q (axis j) i := by
  simpa [axis] using m.sym q (axis j) (axis i)

theorem remainder_atom (l : X →ₗ[ℂ] ℂ) (M : firstSlot r) (x : X) :
    p.remainder x (m.evaluation (firstSlot r) (l.smulRight M)) =
      stack M.val (p.s.comp (m.p (m.representative l x))) := by
  let q := m.representative l x
  have a (i) : m.evaluation (firstSlot r) (l.smulRight M) (m.action.op i x) =
      M.val *ᵥ m.p q (axis i) := m.eval_atom_at l M x (axis i)
  rw [p.remainder_at]
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, m.p q (axis i) j •
        (p.s (axis i)).1 (M.val *ᵥ axis j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [a]
      conv_lhs => rw [← coord_sum (m.p q _),Matrix.mulVec_sum,map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mulVec_smul,map_smul];rfl
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      change _ = (p.s (m.p q (axis j))).1 (M.val *ᵥ axis j)
      conv_rhs => rw [← coord_sum (m.p q _),map_sum,Prod.fst_sum,LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [swap_entry m q i j,map_smul]
      rfl

end Presentation

end Rank41.Seven

#print axioms Rank41.Seven.Presentation.remainder_atom
