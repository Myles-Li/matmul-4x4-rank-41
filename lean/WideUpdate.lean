import PlaneDeletion

/-! # Full support on at least one side -/

noncomputable section
namespace Rank41.Wide
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] (F : Square ℂ ι)

def Broad : Prop :=
  ∃ i j, Eligible (first F i) (first F j) ∧
    (cols (first F i) ⊔ cols (first F j) = ⊤ ∨
      rowSpace (first F i) ⊔ rowSpace (first F j) = ⊤)

omit [Fintype ι] in
theorem broad_flip (h : Broad (reflect F)) : Broad F := by
  obtain ⟨i,j,e,f⟩ := h
  rw [reflect_first,reflect_first,eligible_transpose] at e
  refine ⟨i,j,e,?_⟩
  rw [reflect_first,reflect_first] at f
  simpa only [rowSpace,Matrix.transpose_transpose,or_comm] using f

theorem upper_full {U W : Submodule ℂ V} (h : 3 ≤ finrank ℂ U) (n : ¬W ≤ U) :
    U ⊔ W = ⊤ := by
  have s := Submodule.finrank_lt_finrank_of_lt (show U < U ⊔ W from
    lt_of_le_of_ne le_sup_left (fun e => n (sup_eq_left.mp e.symm)))
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (by rw [dimV]; omega)

omit [Fintype ι] in
theorem small_update (bad : ¬ Broad F) {i j : ι} (a : 3 ≤ (first F i).rank)
    (b : 2 ≤ (first F j).rank) (n : ¬rowSpace (first F j) ≤ rowSpace (first F i)) :
    ∃ c : ℂ, c ≠ 0 ∧ (first F j - c • first F i).rank ≤ 1 := by
  have r : ∃ c : ℂ, (first F j - c • first F i).rank ≤ 1 := by
    by_contra! k
    exact bad ⟨i,j,⟨by omega,fun c => k c,Or.inl a⟩,Or.inr (upper_full (by rw [dimRows]; exact a) n)⟩
  obtain ⟨c,rc⟩ := r
  exact ⟨c,by rintro rfl; simp at rc; omega,rc⟩

theorem update_rows {A B : Mat4} {c : ℂ} (n : c ≠ 0) :
    rowSpace A ≤ rowSpace B ⊔ rowSpace (B - c • A) := by
  rintro _ ⟨v,rfl⟩
  have eq : A.transpose *ᵥ v =
      c⁻¹ • (B.transpose *ᵥ v - (B - c • A).transpose *ᵥ v) := by
    rw [Matrix.transpose_sub,Matrix.transpose_smul,sub_mulVec,smul_mulVec,
      sub_sub_cancel,inv_smul_smul₀ n]
  change A.transpose *ᵥ v ∈ _
  rw [eq]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.mem_sup_left (cols_mem _ _)) (Submodule.mem_sup_right (cols_mem _ _)))

omit [Fintype ι] in
theorem contains_two (bad : ¬ Broad F) {i j : ι} (a : 3 ≤ (first F i).rank)
    (b : (first F j).rank = 2) : rowSpace (first F j) ≤ rowSpace (first F i) := by
  by_contra no
  obtain ⟨c,n,cc⟩ := small_update F bad a b.ge no
  let S := rowSpace (first F j)
  let D := rowSpace (first F j - c • first F i)
  have d : finrank ℂ S = 2 := (dimRows _).trans b
  have v : finrank ℂ D ≤ 1 := (dimRows _).le.trans cc
  have f := Submodule.finrank_sup_add_finrank_inf_eq S D
  have e : rowSpace (first F i) = S ⊔ D :=
    Submodule.eq_of_le_of_finrank_le (update_rows n) (by rw [dimRows]; omega)
  exact no (e.symm ▸ (show S ≤ S ⊔ D from le_sup_left))

theorem update_both {A B C : Mat4} {a b : ℂ} (nb : b ≠ 0)
    (ca : (C - a • A).rank ≤ 1) (cb : (C - b • B).rank ≤ 1)
    {v : V} (av : A *ᵥ v = 0) (bv : B *ᵥ v = 0) (nv : C *ᵥ v ≠ 0) :
    ∃ t : ℂ, (B - t • A).rank ≤ 1 := by
  let D := Submodule.span ℂ {C *ᵥ v}
  have f {L : Mat4} {c : ℂ} (r : (C - c • L).rank ≤ 1) (z : L *ᵥ v = 0) :
      cols (C - c • L) ≤ D := by
    have m : C *ᵥ v ∈ cols (C - c • L) := ⟨v,by
      change (C - c • L) *ᵥ v = C *ᵥ v
      rw [sub_mulVec,smul_mulVec,z,smul_zero,sub_zero]⟩
    exact (low_range r m nv).le
  have s : cols ((C - a • A) - (C - b • B)) ≤ D := by
    rintro _ ⟨x,rfl⟩
    change (_ - _ : Mat4) *ᵥ x ∈ _
    rw [sub_mulVec]
    exact D.sub_mem (f ca av (cols_mem _ _)) (f cb bv (cols_mem _ _))
  have eq : (C - a • A) - (C - b • B) = b • (B - (b⁻¹*a) • A) := by
    rw [smul_sub,smul_smul,mul_inv_cancel_left₀ nb]
    abel
  have t := Submodule.finrank_mono s
  rw [eq,dimCols,matrix_rank_smul nb,show finrank ℂ D = 1 from finrank_span_singleton nv] at t
  exact ⟨_,t⟩

end Rank41.Wide

#print axioms Rank41.Wide.update_both
#print axioms Rank41.Wide.contains_two
