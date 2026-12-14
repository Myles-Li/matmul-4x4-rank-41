import CohortSize

/-! # An equality case for two groups of four active labels -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


open CoefficientRankSum RectangularCompletion

theorem output_budget (m : n ≤ 40) (s : Finset (Fin n)) {D : Submodule ℂ V}
    (d : finrank ℂ D = 2) (supp : ∀ i ∈ s, rowSpace (r.F.output i) ≤ D) :
    s.card ≤ 8 ∧ (8 ≤ s.card → ∃ B : Mat4, B ≠ 0 ∧ ∀ i ∉ s, r.F.right i B = 0) := by
  have h := spin_correct r.correct
  have f (i) : first (spin r.F) i = r.F.output i := entries_pairing _
  have z (i) (hi : i ∈ s) : rowSpace (first (spin r.F) i) ≤ D := f i ▸ supp i hi
  refine ⟨plane_cap _ _ h (by simpa) _ d z,?_⟩
  intro b
  have a := support_deletion _ D sᶜ h (fun i hi => z i (Finset.notMem_compl.mp hi))
    (k := 2) (by rw [d]) min_two
  have t := isolated_dim (spin r.F) D sᶜ
  rw [d] at t
  have c := s.card_compl_add_card
  rw [Fintype.card_fin] at c
  have nz : isolated (spin r.F) D sᶜ ≠ ⊥ := fun e => by rw [e,finrank_bot] at t; omega
  obtain ⟨B,hB,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  refine ⟨B.transpose,fun e => ne (transpose_injective (e.trans transpose_zero.symm)),?_⟩
  intro i hi
  rw [← spin_right,transpose_transpose]
  exact ((isolated_iff _ _ _ _).mp hB).2 i (Finset.mem_compl.mpr hi)

theorem evaluate_block {B : Mat4} {v z : V}
    (quiet : ∀ i, r.F.right i B = 0 ∨ r.F.output i *ᵥ v = 0 ∨ i ∈ r.I ∨
      ∀ M, Respects r.F r.X M → vecMul z M = 0 → r.F.left i M = 0)
    (g : r.Covered) : B *ᵥ v = 0 := by
  apply r.detect_column g z
  intro M h a
  rw [mulVec_mulVec,← recover _ r.correct]
  change atCol v (∑ i, (send r.F M B i) • r.F.output i) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul,send_apply,atCol_apply]
  rcases quiet i with e|e|e|e
  · rw [e,mul_zero,zero_smul]
  · rw [e,smul_zero]
  · rw [h i (r.silent i e),zero_mul,zero_smul]
  rw [e M h a,zero_mul,zero_smul]

theorem two_cohorts (g : r.Covered) (m : n ≤ 40) (p : Eligible (entries r.A) (entries r.N))
    {a b : ℂ} (ab : a ≠ b) {x y v w : V} (nx : x ≠ 0) (ny : y ≠ 0)
    (nv : v ≠ 0) (nw : w ≠ 0)
    (u : vecMulVec x v ∈ r.nodes a) (t : vecMulVec y w ∈ r.nodes b)
    {D : Submodule ℂ V} (d : finrank ℂ D = 2)
    (supp : ∀ i ∈ r.cohort a ∪ r.cohort b, rowSpace (r.F.output i) ≤ D)
    (cross : ∀ i ∈ r.cohort a, r.F.output i *ᵥ w = 0) : False := by
  have l := r.cohort_exact g p u nx nv
  have k := r.cohort_exact g p t ny nw
  obtain ⟨c,s⟩ := r.output_budget m _ d supp
  have dis : Disjoint (r.cohort a) (r.cohort b) := Finset.disjoint_left.mpr fun i ia ib =>
    ab (((r.cohort_mem.mp ia).2).symm.trans (r.cohort_mem.mp ib).2)
  have e := Finset.card_union_of_disjoint dis
  obtain ⟨B,nB,hB⟩ := s (by have := l.1; have := k.1; omega)
  obtain ⟨la,ra⟩ := l.2 (by have := k.1; omega)
  obtain ⟨lb,rb⟩ := k.2 (by have := l.1; omega)
  have zero (i) (hi : i ∉ r.cohort a) (hj : i ∉ r.cohort b) : r.F.right i B = 0 :=
    hB i (fun h => (Finset.mem_union.mp h).elim hi hj)
  have bw : B *ᵥ w = 0 := by
    apply r.evaluate_block (z := y) _ g
    intro i
    by_cases a : i ∈ r.cohort a
    · exact Or.inr (Or.inl (cross i a))
    by_cases b : i ∈ r.cohort b
    · exact Or.inr (Or.inr (Or.inr fun M r z => lb M r z i b))
    exact Or.inl (zero i a b)
  have left (i) (hi : i ∉ r.cohort a) : r.F.right i B = 0 := by
    by_cases b : i ∈ r.cohort b
    · exact rb B bw _ b
    exact zero _ hi b
  have bv : B *ᵥ v = 0 := by
    apply r.evaluate_block (z := x) _ g
    intro i
    by_cases a : i ∈ r.cohort a
    · exact Or.inr (Or.inr (Or.inr fun M r z => la M r z i a))
    exact Or.inl (left _ a)
  apply nB
  apply r.xinj
  rw [map_zero]
  funext i
  have eq : r.F.right i B = 0 := by
    by_cases h : i ∈ r.cohort a
    · exact ra B bv _ h
    exact left _ h
  simp [eq]

end Rank41.Radial

#print axioms Rank41.Radial.two_cohorts
