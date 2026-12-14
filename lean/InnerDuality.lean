import PlaneInputs

/-! # The two complementary inner spaces -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion



variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

abbrev ann (D : Submodule ℂ V) := LinearMap.ker (testRows D)

theorem ann_iff {x : V} : x ∈ ann D ↔ ∀ v ∈ D, x ⬝ᵥ v = 0 := by
  constructor
  · intro h v hv
    exact LinearMap.congr_fun (show testRows D x = 0 from h) ⟨v,hv⟩
  intro h
  exact LinearMap.ext fun v => h _ v.property

theorem ann_dim (D : Submodule ℂ V) : finrank ℂ D + finrank ℂ (ann D) = 4 := by
  have s : Function.Surjective (testRows D) := by
    obtain ⟨r,hr⟩ := D.subtype.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr D.subtype_injective)
    intro f
    obtain ⟨a,h⟩ := dot_form (f.comp r)
    refine ⟨a,LinearMap.ext fun x => ?_⟩
    change a ⬝ᵥ x.val = f x
    rw [dotProduct_comm,← h,LinearMap.comp_apply,
      show r x.val = x from LinearMap.congr_fun hr x]
  have t := (testRows D).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr s,finrank_top,finrank_linearMap,finrank_self,mul_one,dimV] at t
  exact t

theorem ann_ann (D : Submodule ℂ V) : ann (ann D) = D := by
  have l : D ≤ ann (ann D) := by
    intro x h
    exact ann_iff.mpr fun v hv => (dotProduct_comm _ _).trans (ann_iff.mp hv _ h)
  have d := ann_dim D
  have e := ann_dim (ann D)
  exact (Submodule.eq_of_le_of_finrank_le l (by omega)).symm

theorem off_iff (D : Submodule ℂ V) (M : Mat4) :
    M.transpose ∈ columnsIn (ann D) ↔ ∀ x ∈ D, M *ᵥ x = 0 := by
  constructor
  · intro m x h
    apply dot_tests
    intro v
    rw [dotProduct_mulVec,← mulVec_transpose]
    exact ann_iff.mp (m v) x h
  intro z v
  apply ann_iff.mpr
  intro x hx
  rw [mulVec_transpose,← dotProduct_mulVec,z x hx,dotProduct_zero]

theorem inner_zero {M B : Mat4} (m : M ∈ columnsIn (ann D)) (b : B ∈ columnsIn D) :
    M.transpose * B = 0 :=
  annihilate_columns D M.transpose ((off_iff _ _).mp (by rw [transpose_transpose]; exact m)) B b

theorem transpose_correct (h : Correct F) : Correct F.transpose := by
  intro A B
  rw [Formula.eval_transpose,h,transpose_mul,transpose_transpose,transpose_transpose]

omit [Fintype ι] in
theorem double_flip (F : Square ℂ ι) : F.transpose.transpose = F := by
  cases F
  rfl

end Rank41.Restriction

#print axioms Rank41.Restriction.ann_dim
#print axioms Rank41.Restriction.inner_zero
#print axioms Rank41.Restriction.transpose_correct
