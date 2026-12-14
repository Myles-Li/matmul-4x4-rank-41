import Lower41
import Degrees
import Fifteen
import HiddenCriterion
import QuadraticPencil
import SevenAbove
import ZeroFrames

/-! # Independent statement checks and axiom reports

The two examples unfold the conclusions down to ordinary matrix multiplication
and scalar coefficient arrays. The supplementary modules are imported here
so this file also checks that the entire collection can be imported together.
-/

namespace Rank41Audit

abbrev M := Matrix (Fin 4) (Fin 4) ℂ

example (n : ℕ) (l r : Fin n → M →ₗ[ℂ] ℂ) (w : Fin n → M)
    (h : ∀ A B : M, ∑ i, (l i A * r i B) • w i = A * B) : 41 ≤ n :=
  Rank41.lower41 n ⟨l,r,w⟩ h

example (n : ℕ) (α β γ : Fin n → Fin 4 → Fin 4 → ℚ)
    (h : ∀ A B : Matrix (Fin 4) (Fin 4) ℚ, ∀ i k : Fin 4,
      (A * B) i k = ∑ r : Fin n, γ r i k *
        (∑ p : Fin 4 × Fin 4, α r p.1 p.2 * A p.1 p.2) *
        (∑ p : Fin 4 × Fin 4, β r p.1 p.2 * B p.1 p.2)) : 41 ≤ n :=
  Rank41.rational41 n ⟨α,β,γ,h⟩

end Rank41Audit

#check Rank41.lower41
#check Rank41.lower41_rat
#check Rank41.rational41
#print axioms MatMulRank.rank_four_two_four_ge_26
#print axioms RectangularRank26.length_at_least_26
#print axioms CoefficientRankSum.all_rank_sums
#print axioms LowerBoundScalarExtension.complex_formula_of_catalogue
#print axioms Rank41.Nine.no_forty
#print axioms Rank41.lower41
#print axioms Rank41.lower41_rat
#print axioms Rank41.rational41
#print axioms Rank47Anchors.exact_criterion
#print axioms Rank47Anchors.hidden_iff
#print axioms Rank47R1.iffH2
#print axioms ZeroFrames.exact_criterion
