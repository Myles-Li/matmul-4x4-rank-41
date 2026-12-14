import MatrixSupports
import InnerSection

/-! # First coefficients under an inner restriction -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {k : ℕ} (F : Square ℂ ι)

def retain (s : Finset ι) : Square ℂ ↥s :=
  ⟨fun i => F.left i,fun i => F.right i,fun i => F.output i⟩

theorem retain_eval (h : Correct F) (s : Finset ι) (M B : Mat4)
    (z : ∀ i ∉ s, F.left i M = 0 ∨ F.right i B = 0) :
    (retain F s).eval M B = M * B := by
  classical
  let f : ι → Mat4 := fun i => (F.left i M * F.right i B) • F.output i
  have sub : ∀ i, f i ≠ 0 → i ∈ s := by
    intro i hi
    by_contra no
    exact hi (by unfold f; rw [mul_eq_zero.mpr (z i no),zero_smul])
  exact ((Finset.sum_subtype s (fun _ => Iff.rfl) f).symm.trans
    (Fintype.sum_subset sub)).trans (h _ _)

omit [Fintype ι] in
theorem restricted_read (i : ι) (L : Mat ℂ k 4) (A : Mat ℂ 4 k) :
    F.left i (A * L) = ∑ a, ∑ b, (first F i * L.transpose) a b * A a b := by
  have m := pairing_entries (F.left i)
  conv_lhs => rw [← m]
  change ∑ a, ∑ b, first F i a b * (A * L) a b = _
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

omit [Fintype ι] in
theorem vanish_read {D : Submodule ℂ V} {i : ι} (supp : rowSpace (first F i) ≤ D)
    (L : Mat ℂ k 4) (z : ∀ v ∈ D, L *ᵥ v = 0) (A : Mat ℂ 4 k) : F.left i (A * L) = 0 := by
  have eq : L * (first F i).transpose = 0 := by
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec,zero_mulVec]
    exact z _ (supp (cols_mem _ _))
  have et := congrArg Matrix.transpose eq
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] at et
  rw [restricted_read,et]
  simp

omit [Fintype ι] in
theorem restricted_first (L : Mat ℂ 3 4) (D : Mat ℂ 4 3) (h : L * D = 1) (i : ι) :
    first (sectionFormula F L D h) i = first F i * L.transpose := by
  ext a b
  change F.left i ((Matrix.single a b (1 : ℂ)) * L) = _
  rw [restricted_read]
  simp [Matrix.single_apply,ite_and]

theorem matrix_kernel_section (D : Submodule ℂ V) (hk : k + finrank ℂ D = 4) :
    ∃ (L : Mat ℂ k 4) (J : Mat ℂ 4 k), L * J = 1 ∧ ∀ v ∈ D, L *ᵥ v = 0 := by
  have dim : finrank ℂ (V ⧸ D) = finrank ℂ (Fin k → ℂ) := by
    have d := D.finrank_quotient_add_finrank
    rw [dimV] at d
    rw [finrank_pi,Fintype.card_fin]
    omega
  let E := LinearEquiv.ofFinrankEq _ _ dim
  let L := E.toLinearMap.comp D.mkQ
  have su : Function.Surjective L := E.surjective.comp D.mkQ_surjective
  obtain ⟨J,hJ⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr su)
  refine ⟨L.toMatrix',J.toMatrix',?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp,hJ,LinearMap.toMatrix'_id]
  · intro v hv
    rw [LinearMap.toMatrix'_mulVec]
    change E (D.mkQ v) = 0
    rw [show D.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero D).mpr hv,map_zero]

end Rank41

#print axioms Rank41.matrix_kernel_section
#print axioms Rank41.restricted_first
