import WideUpdate
import OutsideBlock

/-! # A broad pencil when a coefficient has rank three -/

noncomputable section
namespace Rank41.Wide
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Triangular
variable {ι : Type} [Fintype ι] (F : Square ℂ ι)


theorem no_two_when_outside (h : Correct F) (size : Fintype.card ι ≤ 40)
    (bad : ¬ Broad F) {i j : ι} (a : (first F i).rank = 3)
    (b : 3 ≤ (first F j).rank) (n : ¬rowSpace (first F j) ≤ rowSpace (first F i))
    (k : ι) (two : (first F k).rank = 2) : False := by
  have no_full (t) : (first F t).rank ≤ 3 := by
    by_contra! high
    have full := Submodule.eq_top_of_finrank_eq (show finrank ℂ (rowSpace (first F t)) = finrank ℂ V by
      rw [dimRows,dimV]; exact le_antisymm (matrix_rank_cap _) high)
    have u (c : ℂ) : 2 ≤ (first F k - c • first F t).rank := by
      by_cases n : c = 0
      · simp [n,two]
      have g := matrix_rank_sub (first F k) (first F k - c • first F t)
      rw [sub_sub_cancel,matrix_rank_smul n,two] at g
      omega
    exact bad ⟨t,k,⟨by omega,u,Or.inl (by omega)⟩,Or.inr (by rw [full,top_sup_eq])⟩
  have e : rowSpace (first F k) = rowSpace (first F i) ⊓ rowSpace (first F j) := by
    have m := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace (first F i)) (rowSpace (first F j))
    rw [upper_full (by rw [dimRows,a]) n,finrank_top,dimV,dimRows,dimRows] at m
    apply Submodule.eq_of_le_of_finrank_le
      (le_inf (contains_two F bad a.ge two) (contains_two F bad b two))
    rw [dimRows,two]
    have := no_full j
    omega
  apply thin_deleted F h size k two
  intro s
  have d := no_full s
  by_cases low : (first F s).rank ≤ 1
  · exact Or.inl low
  refine Or.inr ⟨?_,d⟩
  by_cases r : 3 ≤ (first F s).rank
  · exact contains_two F bad r two
  have l : (first F s).rank = 2 := by omega
  exact (Submodule.eq_of_le_of_finrank_le (show rowSpace (first F s) ≤ rowSpace (first F k)
    from e.symm ▸ le_inf (contains_two F bad a.ge l) (contains_two F bad b l))
    (by rw [dimRows,dimRows,l,two])).ge

theorem three_row (h : Correct F) (size : Fintype.card ι ≤ 40)
    {i j : ι} (a : (first F i).rank = 3)
    (b : 2 ≤ (first F j).rank) (n : ¬rowSpace (first F j) ≤ rowSpace (first F i)) :
    Broad F := by
  classical
  by_contra bad
  have big : 3 ≤ (first F j).rank := by
    by_contra! l
    exact n (contains_two F bad a.ge (by omega))
  obtain ⟨v,va,vj⟩ : ∃ v, first F i *ᵥ v = 0 ∧ first F j *ᵥ v ≠ 0 := by
    by_contra! m
    exact n (row_inclusion m)
  obtain ⟨s,_,cs⟩ := small_update F bad a.ge b n
  have up (k) : ∃ t : ℂ, (first F k - t • first F i).rank ≤ 1 := by
    by_cases lo : (first F k).rank ≤ 1
    · exact ⟨0,by simpa using lo⟩
    by_cases ext : rowSpace (first F k) ≤ rowSpace (first F i)
    · have d : 3 ≤ (first F k).rank := by
        by_contra! tiny
        exact no_two_when_outside F h size bad a big n k (by omega)
      obtain ⟨t,nt,ct⟩ := small_update F bad d b (fun z => n (z.trans ext))
      have kv : first F k *ᵥ v = 0 := by
        apply dot_tests
        intro u
        rw [dotProduct_mulVec]
        exact (row_annihilator _ _).mp (ext (rows_mem _ _)) v va
      exact update_both nt cs ct va kv vj
    · obtain ⟨t,_,ct⟩ := small_update F bad a.ge (by omega) ext
      exact ⟨t,ct⟩
  choose c hc using up
  let t := fun j => if j = i then (1 : ℂ) else c j
  have u := (reference_bound F h a t).1
  have z : ∑ j, (first F j - t j • first F i).rank ≤
      ∑ j : ι, if j = i then (0 : ℕ) else 1 := by
    apply Finset.sum_le_sum
    intro j _
    by_cases e : j = i
    · subst j; simp [t]
    · simpa only [t,if_neg e] using hc j
  have bound := u.trans z
  have eq : (Finset.univ.filter fun j : ι => ¬ j = i) = Finset.univ.erase i := by
    ext k; simp
  simp [Finset.sum_ite,eq,Finset.card_erase_of_mem] at bound
  omega

theorem three (h : Correct F) (size : Fintype.card ι ≤ 40)
    {i : ι} (a : (first F i).rank = 3) : Broad F := by
  obtain ⟨j,b,n|n⟩ := outside F h size a
  · apply broad_flip
    apply three_row (reflect F) (reflect_correct F h) size
      (i := i) (j := j) (by rw [reflect_rank,a]) (by rw [reflect_rank]; exact b)
    simpa only [reflect_first,rowSpace,Matrix.transpose_transpose] using n
  · exact three_row F h size a b n

end Rank41.Wide

#print axioms Rank41.Wide.three
