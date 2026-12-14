import MatrixSupports
import EligiblePencil

/-! # Disjoint supports and mixed ranks -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


theorem dot_form (f : V →ₗ[ℂ] ℂ) : ∃ a : V, ∀ u : V, f u = u ⬝ᵥ a := by
  refine ⟨fun i => f (Pi.single i 1),?_⟩
  intro u
  have eq : u = ∑ i, u i • (Pi.single i (1 : ℂ) : V) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [eq,map_sum]
  simp [dotProduct]

theorem separate_vec {W : Submodule ℂ V} {a : V} (h : a ∉ W) :
    ∃ v : V, a ⬝ᵥ v ≠ 0 ∧ ∀ u ∈ W, u ⬝ᵥ v = 0 := by
  obtain ⟨f,fa,z⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨v,hv⟩ := dot_form f
  exact ⟨v,by rwa [← hv],fun u hu => (hv u).symm.trans (z hu)⟩

theorem dot_tests {u : V} (h : ∀ a : V, a ⬝ᵥ u = 0) : u = 0 := by
  funext i
  simpa using h (Pi.single i 1)

theorem row_annihilator (A : Mat4) (w : V) :
    w ∈ rowSpace A ↔ ∀ v : V, A *ᵥ v = 0 → w ⬝ᵥ v = 0 := by
  constructor
  · rintro ⟨u,rfl⟩ v hv
    change (A.transpose *ᵥ u) ⬝ᵥ v = 0
    rw [mulVec_transpose,← dotProduct_mulVec,hv,dotProduct_zero]
  · intro h
    by_contra no
    obtain ⟨v,nv,z⟩ := separate_vec no
    apply nv
    apply h
    apply dot_tests
    intro u
    rw [dotProduct_mulVec]
    exact z _ (rows_mem _ _)

theorem col_annihilator (A : Mat4) (w : V) :
    w ∈ cols A ↔ ∀ v : V, vecMul v A = 0 → w ⬝ᵥ v = 0 := by
  simpa [rowSpace,mulVec_transpose] using row_annihilator A.transpose w

theorem row_inclusion {A B : Mat4} (h : ∀ v, B *ᵥ v = 0 → A *ᵥ v = 0) :
    rowSpace A ≤ rowSpace B :=
  fun w hw => (row_annihilator _ w).mpr fun v hv => (row_annihilator _ _).mp hw v (h v hv)

theorem separated_diffs {A B : Mat4} (sep : Disjoint (cols A) (cols B))
    {c : ℂ} (nc : c ≠ 0) :
    rowSpace A ⊔ rowSpace B ≤ rowSpace (B - c • A) := by
  have d (v : V) (h : (B - c • A) *ᵥ v = 0) : A *ᵥ v = 0 ∧ B *ᵥ v = 0 := by
    rw [sub_mulVec,smul_mulVec,sub_eq_zero] at h
    have e : B *ᵥ v = 0 := Submodule.disjoint_def.mp sep _
      (h.symm ▸ (cols A).smul_mem c (cols_mem A v) : B *ᵥ v ∈ cols A) (cols_mem B v)
    exact ⟨(smul_eq_zero.mp (h.symm.trans e)).resolve_left nc,e⟩
  exact sup_le (row_inclusion (fun v h => (d v h).1)) (row_inclusion (fun v h => (d v h).2))

theorem eligible_separated {A B : Mat4} (ra : A.rank = 2) (rb : B.rank = 2)
    (sep : Disjoint (cols A) (cols B)) (ne : rowSpace A ≠ rowSpace B) : Eligible A B := by
  have lt : 3 ≤ finrank ℂ (rowSpace A ⊔ rowSpace B : Submodule ℂ V) := by
    by_contra! small
    have l : rowSpace A = rowSpace A ⊔ rowSpace B :=
      Submodule.eq_of_le_of_finrank_le le_sup_left (by rw [dimRows,ra]; exact Nat.le_of_lt_succ small)
    have r : rowSpace B = rowSpace A ⊔ rowSpace B :=
      Submodule.eq_of_le_of_finrank_le le_sup_right (by rw [dimRows,rb]; exact Nat.le_of_lt_succ small)
    exact ne (l.trans r.symm)
  have b (c : ℂ) (nc : c ≠ 0) : 3 ≤ (B - c • A).rank := by
    have g := Submodule.finrank_mono (separated_diffs sep nc)
    rw [dimRows] at g
    exact lt.trans g
  refine ⟨ra.ge,?_,Or.inr ?_⟩
  · intro c
    by_cases h : c = 0
    · simp [h,rb]
    exact le_trans (by decide) (b c h)
  · simpa [add_comm] using b (-1) (neg_ne_zero.mpr one_ne_zero)

theorem eligible_transpose {A B : Mat4} :
    Eligible A.transpose B.transpose ↔ Eligible A B := by
  have sm (c : ℂ) : (B.transpose - c • A.transpose).rank = (B - c • A).rank := by
    rw [← Matrix.transpose_smul,← Matrix.transpose_sub,Matrix.rank_transpose]
  have sa : (A.transpose + B.transpose).rank = (A+B).rank := by
    rw [← Matrix.transpose_add,Matrix.rank_transpose]
  constructor <;> rintro ⟨a,d,h⟩ <;>
    exact ⟨by simpa using a,fun c => by simpa only [sm] using d c,by simpa [sa] using h⟩

end Rank41

#print axioms Rank41.eligible_separated
