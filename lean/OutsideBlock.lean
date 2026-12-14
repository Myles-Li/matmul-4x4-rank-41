import CommonBlock

/-! # Forcing a coefficient outside a prescribed support -/

noncomputable section
namespace Rank41.Wide
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] (F : Square ℂ ι)

theorem rank_total (S : Finset ι) (k : ℕ)
    (low : ∀ i ∉ S, (first F i).rank ≤ 1) (high : ∀ i ∈ S, (first F i).rank ≤ 1 + k) :
    ∑ i, (first F i).rank ≤ Fintype.card ι + k * S.card := by
  classical
  have b : ∑ i, (first F i).rank ≤ ∑ i : ι, (1 + if i ∈ S then k else 0) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases h : i ∈ S
    · rw [if_pos h]; exact high _ h
    · rw [if_neg h,add_zero]; exact low _ h
  simpa [Finset.sum_add_distrib,Nat.mul_comm] using b

theorem outside (h : Correct F) (size : Fintype.card ι ≤ 40) {i : ι}
    (hi : (first F i).rank = 3) :
    ∃ j, 2 ≤ (first F j).rank ∧
      (¬cols (first F j) ≤ cols (first F i) ∨ ¬rowSpace (first F j) ≤ rowSpace (first F i)) := by
  classical
  by_contra! m
  let S := highSet F
  have ha (j) (hj : j ∈ S) := m j ((in_high F _).mp hj)
  have sm (j) (hj : j ∉ S) : (first F j).rank ≤ 1 := le_of_not_gt (fun a => hj ((in_high F _).mpr a))
  have cap (j) (hj : j ∈ S) : (first F j).rank ≤ 3 :=
    (Submodule.finrank_mono (ha _ hj).1).trans hi.le
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show LinearMap.ker (first F i).transpose.mulVecLin ≠ ⊥ from by
      intro a
      have u := ker_dim (first F i).transpose
      rw [a,finrank_bot,Matrix.rank_transpose,hi] at u
      contradiction)
  have off (j) (hj : j ∈ S) : (first F j).transpose *ᵥ x = 0 := by
    apply dot_tests
    intro v
    rw [dotProduct_mulVec,← mulVec_transpose,Matrix.transpose_transpose]
    exact (col_annihilator _ _).mp ((ha _ hj).1 (cols_mem _ _)) x
      (by rw [← mulVec_transpose]; exact hx)
  have a := common_block F h _ ((dimRows _).trans hi) nx Sᶜ
    (fun j hj => sm _ (Finset.mem_compl.mp hj))
    (fun j hj => (ha _ (Finset.notMem_compl.mp hj)).2)
    (fun j hj => off _ (Finset.notMem_compl.mp hj))
  have t := S.card_compl_add_card
  have b := rank_total F S 2 sm cap
  have low : 64 ≤ ∑ j, (first F j).rank := (all_rank_sums F h).1
  have small : ∑ j, (first F j).rank ≤ 64 := by omega
  obtain ⟨j,hj,nj,rj⟩ : ∃ j ∈ S, j ≠ i ∧ (first F j).rank = 3 := by
    by_contra! none
    have e : ∑ j, (first F j).rank ≤
        ∑ j, ((1 + if j ∈ S then 1 else 0) + (if j = i then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases jh : j ∈ S
      · rw [if_pos jh]
        have w := cap _ jh
        by_cases eq : j = i
        · rw [if_pos eq]; omega
        · rw [if_neg eq]; have g := none j jh eq; omega
      · rw [if_neg jh]; exact (sm _ jh).trans (by omega)
    simp [Finset.sum_add_distrib] at e
    omega
  exact same_impossible F h small nj hi
    (Submodule.eq_of_le_of_finrank_le (ha j hj).1 (hi.trans rj.symm).le)

end Rank41.Wide

#print axioms Rank41.Wide.outside
