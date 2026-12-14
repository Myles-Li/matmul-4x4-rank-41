import WideThree

/-! # Full support in the selected orientation -/

noncomputable section
namespace Rank41.Wide
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] (F : Square ℂ ι)

theorem full_four (h : Correct F) (size : Fintype.card ι ≤ 40)
    {i : ι} (f : (first F i).rank = 4) : Broad F := by
  by_contra bad
  have high (j) (hj : 2 ≤ (first F j).rank) : (first F j).rank = 4 := by
    have a := matrix_rank_cap (first F j)
    have no : (first F j).rank ≠ 3 := fun e => bad (three F h size e)
    by_contra ne
    have d : (first F j).rank = 2 := by omega
    have u (c : ℂ) : 2 ≤ (first F j - c • first F i).rank := by
      by_cases hn : c = 0
      · simp [hn,d]
      have g := matrix_rank_sub (first F j) (first F j - c • first F i)
      rw [sub_sub_cancel,matrix_rank_smul hn,d,f] at g
      omega
    exact bad ⟨i,j,⟨by omega,u,Or.inl (by omega)⟩,Or.inl
      (top_unique ((Submodule.eq_top_of_finrank_eq (f.trans dimV.symm :
        finrank ℂ (cols (first F i)) = finrank ℂ V)).ge.trans le_sup_left))⟩
  obtain ⟨j,k,e⟩ := rank_four_selects F h size i f
  have v : cols (first F j) = ⊤ := Submodule.eq_top_of_finrank_eq
    ((high j e.first).trans dimV.symm)
  exact bad ⟨j,k,e,Or.inl (by rw [v,top_sup_eq])⟩

theorem split_top {A B : Mat4} (a : A.rank = 2) (b : B.rank = 2)
    (d : Disjoint (cols A) (cols B)) : cols A ⊔ cols B = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have q := Submodule.finrank_sup_add_finrank_inf_eq (cols A) (cols B)
  rw [d.eq_bot,finrank_bot,dimCols,dimCols,a,b,add_zero] at q
  exact q.trans dimV.symm

theorem broad (h : Correct F) (size : Fintype.card ι ≤ 40) :
    Broad F := by
  classical
  by_contra bad
  have low (i) : (first F i).rank ≤ 2 := by
    have n3 : (first F i).rank ≠ 3 := fun e => bad (three F h size e)
    have n4 : (first F i).rank ≠ 4 := fun e => bad (full_four F h size e)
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
    exact bad ⟨j,k,eligible_separated (r j) (r k) sep ne,Or.inl (split_top (r j) (r k) sep)⟩
  · intro j k sep
    by_contra ne
    refine bad ⟨j,k,eligible_transpose.mp (eligible_separated ?_ ?_ sep ?_),Or.inr ?_⟩
    · rw [Matrix.rank_transpose,r]
    · rw [Matrix.rank_transpose,r]
    · simpa only [rowSpace,Matrix.transpose_transpose] using ne
    exact split_top (A := (first F j).transpose) (B := (first F k).transpose)
      (by rw [Matrix.rank_transpose,r]) (by rw [Matrix.rank_transpose,r]) sep

theorem oriented (h : Correct F) (size : Fintype.card ι ≤ 40) :
    ∃ (G : Square ℂ ι) (i j : ι), Correct G ∧ Eligible (first G i) (first G j) ∧
      cols (first G i) ⊔ cols (first G j) = ⊤ := by
  obtain ⟨i,j,e,a|b⟩ := broad F h size
  · exact ⟨F,i,j,h,e,a⟩
  · refine ⟨reflect F,i,j,reflect_correct _ h,?_,?_⟩
    · rw [reflect_first,reflect_first,eligible_transpose]
      exact e
    · rw [reflect_first,reflect_first]
      exact b

end Rank41.Wide

#print axioms Rank41.Wide.broad
#print axioms Rank41.Wide.oriented
