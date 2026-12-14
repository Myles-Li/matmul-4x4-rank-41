import ExtraFixedRows

/-! # Total degree of the centered column -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Arc
variable (f : Arc s)

def total (k : Fin 4 → T) := ∑ i, f.rowPrice (k i)

theorem price_total (k : Fin 4 → T) :
    f.total k + 4 = 4 * f.d + ∑ i, movingCost (k i) := by
  have h := f.degree
  simp only [total,Fin.sum_univ_four,rowPrice]
  omega

theorem price_minor (k : Fin 4 → T) (j : Fin 4) :
    2 ≤ ∑ i, replacement 0 (f.rowPrice ∘ k) j i ∧
    (∑ i, replacement 0 (f.rowPrice ∘ k) j i) - 1 + movingCost (k j) = f.total k - f.d := by
  have h := f.degree
  have x := (replacement_eq 0 (f.rowPrice ∘ k) j).2
  rw [Nat.sub_zero,Function.comp_apply] at x
  change _ + f.rowPrice (k j) = f.total k at x
  have l := f.price_total k
  have u := cost_le (k j)
  exact (show ∀ d v z b t : ℕ, 3 ≤ d → v ≤ 1 → z + (d+v-1) = t → t + 4 = 4*d + b →
    2 ≤ z ∧ z-1+v = t-d by intros; omega) _ _ _ _ _ h u x l

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.price_minor
