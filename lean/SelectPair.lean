import RankFourSelection
import SeparateSupports
import RankTwoPool

/-! # Every short exact formula admits an eligible pair of first reads -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] (F : Square ℂ ι)

theorem select_pair (h : Correct F) (size : Fintype.card ι ≤ 40) :
    Selected F := by
  classical
  by_contra bad
  have low (i) : (first F i).rank ≤ 2 := by
    have n3 : (first F i).rank ≠ 3 := fun e => bad (rank_three_selects F h size i e)
    have n4 : (first F i).rank ≠ 4 := fun e => bad (rank_four_selects F h size i e)
    have cap := matrix_rank_cap (first F i)
    omega
  have a := Plane.col_pool F h size low
  have b := Plane.row_pool F h size low
  have many := rank_two_count F h size low
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (highSet F).card by omega)
  let _ : Nonempty ↥(highSet F) := ⟨⟨i,hi⟩⟩
  have r (j : ↥(highSet F)) : (first F j).rank = 2 :=
    le_antisymm (low j) ((in_high _ _).mp j.property)
  refine Plane.incompatible (a.spread b) (b.spread a) ?_ ?_
  · intro j k sep
    by_contra ne
    exact bad ⟨j,k,eligible_separated (r j) (r k) sep ne⟩
  · intro j k sep
    by_contra ne
    refine bad ⟨j,k,eligible_transpose.mp (eligible_separated ?_ ?_ sep ?_)⟩
    · rw [Matrix.rank_transpose,r]
    · rw [Matrix.rank_transpose,r]
    · simpa only [rowSpace,Matrix.transpose_transpose] using ne

end Rank41

#print axioms Rank41.select_pair
