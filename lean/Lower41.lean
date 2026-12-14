import NineExclusion

/-! # A lower bound of 41 for exact bilinear four-by-four matrix multiplication

The rational conclusion uses the coefficient equations of the catalogue.
The complex statement quantifies over all lengths and all linear reads.
-/

namespace Rank41

open OMA.S_aist_rank_4x4_matrix_multiplication_char0

theorem lower41 : LowerBound ℂ 41 :=
  (lower_iff 40).mpr fun F h _ => Nine.no_forty F h

theorem lower41_rat : LowerBound ℚ 41 := by
  intro n F h
  exact lower41 n _ (LowerBoundScalarExtension.extendFormula_correct (algebraMap ℚ ℂ) F h)

theorem rational41 : ∀ r, HasRankDecomposition r → 41 ≤ r :=
  catalogue_of_complex lower41

end Rank41

#print axioms Rank41.lower41
#print axioms Rank41.lower41_rat
#print axioms Rank41.rational41
