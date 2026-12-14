import CyclicWeights

/-! # Purity for a single weight -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}

variable {r : Radial 40} {m : Model X y} {v : V}

namespace Rows
variable (w : Rows r m)

theorem pure_of_unique (w : Rows r m) (q : ∀ u ∈ w.weights, u = v) :
    w.image ≤ single (m := m) v := by
  by_cases a : w.image = ⊥
  · rw [a];exact bot_le
  obtain ⟨u,p⟩ := w.some_weight a
  have k : v ∈ w.weights := (q u p) ▸ p
  apply First.pure
  intro i
  rw [← w.diff_image]
  apply pure_of_unique (w.diff v i)
  intro t b
  apply q
  intro e
  apply b
  apply bot_unique
  exact (inf_le_inf_right _ (w.diff_le v i)).trans (show w.fiber t ≤ ⊥ from e.le)
termination_by finrank ℂ w.image
decreasing_by exact w.diff_lt k _

end Rows

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Rows.pure_of_unique
