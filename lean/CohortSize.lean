import AnchorSlice
import FourSpectra

/-! # A supported rank-one test requires four active labels -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


open scoped Classical
def cohort (c : ℂ) := r.groupAt c \ r.I

theorem cohort_mem {c : ℂ} {i} : i ∈ r.cohort c ↔ i ∉ r.I ∧ r.ratio i = c := by
  simp only [cohort,Finset.mem_sdiff,groupAt,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

theorem cohort_size {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    {s : Finset (Fin n)} {A : X →ₗ[ℂ] V} (L : X →ₗ[ℂ] (↥s → ℂ))
    (a : Function.Surjective A) (h : ∀ x, L x = 0 → A x = 0) :
    4 ≤ s.card ∧ (s.card ≤ 4 → ∀ x, A x = 0 → L x = 0) := by
  have j := rk_mono h
  have d : rk A = 4 := by rw [rk,LinearMap.range_eq_top.mpr a,finrank_top,dimV]
  have m : rk L ≤ s.card := (Submodule.finrank_le (LinearMap.range L)).trans (by simp)
  refine ⟨d.ge.trans (j.trans m),fun small x hx => ?_⟩
  have t := A.finrank_range_add_finrank_ker
  have u := L.finrank_range_add_finrank_ker
  unfold rk at *
  have e := Submodule.eq_of_le_of_finrank_le (show LinearMap.ker L ≤ LinearMap.ker A from
    fun _ z => h _ z) (by omega)
  exact e.ge (show x ∈ LinearMap.ker A from hx)

variable {c : ℂ} {z v : V}

theorem cohort_zeros (s : vecMulVec z v ∈ r.nodes c) {M B : Mat4}
    (m : Respects r.F r.X M) (h : ∀ i ∈ r.cohort c, r.F.left i M * r.F.right i B = 0) :
    vecMul z M ⬝ᵥ (B *ᵥ v) = 0 := by
  rw [← dotProduct_mulVec,mulVec_mulVec,← pairing_outer,← recover r.F r.correct,
    pairing_swap,pair_out]
  apply Finset.sum_eq_zero
  intro i _
  rw [send_apply]
  by_cases e : i ∈ r.groupAt c
  · by_cases hi : i ∈ r.I
    · rw [m _ (r.silent _ hi),zero_mul,zero_mul]
    rw [h i (Finset.mem_sdiff.mpr ⟨e,hi⟩),zero_mul]
  rw [s i e,mul_zero]

theorem cohort_exact (g : r.Covered) (p : Eligible (entries r.A) (entries r.N))
    (s : vecMulVec z v ∈ r.nodes c) (nz : z ≠ 0) (nv : v ≠ 0) :
    4 ≤ (r.cohort c).card ∧ ((r.cohort c).card ≤ 4 →
      (∀ M, Respects r.F r.X M → vecMul z M = 0 → ∀ i ∈ r.cohort c, r.F.left i M = 0) ∧
      (∀ B : Mat4, B *ᵥ v = 0 → ∀ i ∈ r.cohort c, r.F.right i B = 0)) := by
  let L : Mat4 →ₗ[ℂ] (↥(r.cohort c) → ℂ) :=
    LinearMap.pi fun i => (r.F.left i).comp r.adjust
  let R : Mat4 →ₗ[ℂ] (↥(r.cohort c) → ℂ) :=
    LinearMap.pi fun i => r.F.right i
  have a := r.eligible_slice p nz
  have b := onto_column nv
  have m (M) := g _ (r.adjust_A M) (r.adjust_N M)
  have l (M) (e : L M = 0) : ((atRow z).comp r.adjust) M = 0 := by
    apply dot_tests
    intro u
    obtain ⟨B,rfl⟩ := b u
    rw [dotProduct_comm]
    exact r.cohort_zeros s (m M) fun i hi =>
      mul_eq_zero_of_left (congrFun e (⟨i,hi⟩ : ↥(r.cohort c))) _
  have t (B) (e : R B = 0) : atCol v B = 0 := by
    apply dot_tests
    intro u
    obtain ⟨M,rfl⟩ := a u
    exact r.cohort_zeros s (m M) fun i hi =>
      mul_eq_zero_of_right _ (congrFun e (⟨i,hi⟩ : ↥(r.cohort c)))
  have w := cohort_size L a l
  refine ⟨w.1,fun low => ⟨?_,?_⟩⟩
  · intro M mM e i hi
    have q : r.adjust M = M := by
      have u : r.A M = 0 := mM _ r.g.ax
      have j : r.N M = 0 := mM _ r.g.nx
      rw [adjust_eq,u,j,zero_smul,zero_smul,sub_zero,sub_zero]
    have a' : ((atRow z).comp r.adjust) M = 0 := by rw [LinearMap.comp_apply,q,atRow_apply,e]
    rw [← q]
    exact congrFun (w.2 low M a') (⟨i,hi⟩ : ↥(r.cohort c))
  exact fun B u i hi =>
    congrFun ((cohort_size R b t).2 low B u) (⟨i,hi⟩ : ↥(r.cohort c))

end Rank41.Radial

#print axioms Rank41.Radial.cohort_exact
