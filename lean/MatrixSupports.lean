import MatrixEntries

/-! # The two support spaces of a coefficient matrix -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


abbrev cols (A : Mat4) := LinearMap.range A.mulVecLin
abbrev rowSpace (A : Mat4) := cols A.transpose

theorem dimV : finrank ℂ V = 4 := by simp [V,V4]

theorem dimM : finrank ℂ Mat4 = 16 := by simp [M4,Mat4,Mat,finrank_matrix]

theorem dimCols (A : Mat4) : finrank ℂ (cols A) = A.rank := rfl

theorem dimRows (A : Mat4) : finrank ℂ (rowSpace A) = A.rank := Matrix.rank_transpose A

theorem ker_dim (A : Mat4) : A.rank + finrank ℂ (LinearMap.ker A.mulVecLin) = 4 :=
  A.mulVecLin.finrank_range_add_finrank_ker.trans dimV

theorem cols_mem (A : Mat4) (v : V) : A *ᵥ v ∈ cols A := ⟨v,rfl⟩

theorem rows_mem (A : Mat4) (v : V) : vecMul v A ∈ rowSpace A := by
  rw [← mulVec_transpose]
  exact cols_mem _ _

theorem matrix_rank_cap (A : Mat4) : A.rank ≤ 4 := by simpa using A.rank_le_card_width

theorem matrix_rank_add (A B : Mat4) : (A+B).rank ≤ A.rank + B.rank := by
  have sub : cols (A+B) ≤ cols A ⊔ cols B := by
    rintro _ ⟨v,rfl⟩
    change (A+B) *ᵥ v ∈ _
    rw [add_mulVec]
    exact Submodule.add_mem_sup (cols_mem A v) (cols_mem B v)
  have a := Submodule.finrank_mono sub
  have b := Submodule.finrank_sup_add_finrank_inf_eq (cols A) (cols B)
  simp only [dimCols] at a b
  omega

theorem matrix_rank_smul_le (c : ℂ) (A : Mat4) : (c • A).rank ≤ A.rank := by
  have sub : cols (c • A) ≤ cols A := by
    rintro _ ⟨v,rfl⟩
    change (c • A) *ᵥ v ∈ _
    rw [smul_mulVec]
    exact (cols A).smul_mem c (cols_mem _ _)
  exact Submodule.finrank_mono sub

theorem matrix_rank_smul {c : ℂ} (ne : c ≠ 0) (A : Mat4) : (c • A).rank = A.rank := by
  have a := matrix_rank_smul_le c⁻¹ (c • A)
  rw [inv_smul_smul₀ ne] at a
  exact le_antisymm (matrix_rank_smul_le _ _) a

theorem matrix_rank_sub (A B : Mat4) : (A-B).rank ≤ A.rank + B.rank := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ B]
  exact (matrix_rank_add _ _).trans (Nat.add_le_add_left (matrix_rank_smul_le _ _) _)

theorem high_range (A : Mat4) (h : A.rank = 4) : Function.Surjective A.mulVecLin :=
  LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (h.trans dimV.symm))

theorem low_range {A : Mat4} (h : A.rank ≤ 1) {u : V} (hu : u ∈ cols A) (nu : u ≠ 0) :
    cols A = Submodule.span ℂ {u} := by
  symm
  apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
  rw [finrank_span_singleton nu]
  exact h

theorem cols_zero {A : Mat4} (h : (∀ u ∈ cols A, u = (0 : V))) : A = 0 := by
  apply Matrix.mulVec_injective
  funext v
  exact (h _ (cols_mem _ _)).trans (zero_mulVec v).symm

theorem low_collinear {A : Mat4} (h : A.rank ≤ 1) {u : V} (hu : u ∈ cols A) (nu : u ≠ 0) :
    ∃ w : V, A = vecMulVec u w := by
  have e := low_range h hu nu
  have hcol (i : Fin 4) : ∃ c : ℂ, c • u = A *ᵥ Pi.single i 1 :=
    Submodule.mem_span_singleton.mp (e ▸ cols_mem A _)
  choose w hw using hcol
  refine ⟨w,?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [outer_apply,dotProduct_single,mul_one,hw]

end Rank41

#print axioms Rank41.low_collinear
#print axioms Rank41.matrix_rank_add
