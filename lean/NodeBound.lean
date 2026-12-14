import NodeTests

/-! # At most one independent test per diagonal value -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


theorem gap_off (μ : ℂ) (B : r.pairSpace) : vecMul r.y (r.gapInput μ B) = 0 := by
  have h := r.pair_rows (r.mate_eq B)
  exact r.U.sub_mem h.2 (r.U.smul_mem _ h.1)

theorem silent_unit (two : r.I.card = 2) {k} (hk : k ∈ r.I) :
    ∃ a, r.F.left k (vecMulVec a r.y) = 1 ∧
      ∀ i ∈ r.I, i ≠ k → r.F.left i (vecMulVec a r.y) = 0 := by
  have eq := Finset.eq_of_subset_of_card_le r.ij_subset (r.ij_size.symm ▸ two.le)
  rw [← eq] at hk ⊢
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk ⊢
  rcases hk with rfl | rfl
  · refine ⟨r.d,r.g.ad,?_⟩
    rintro i (rfl|rfl) h
    · contradiction
    exact r.g.nd
  · refine ⟨r.e,r.g.ne,?_⟩
    rintro i (rfl|rfl) h
    · exact r.g.ae
    contradiction

theorem gap_seen (two : r.I.card = 2) {μ : ℂ} {C : Mat4} (h : C ∈ r.nodes μ)
    {k} (hk : pairing (r.F.output k) C ≠ 0) (B : r.pairSpace) :
    r.F.right k (r.gapInput μ B) = 0 := by
  by_cases hi : k ∈ r.I
  · obtain ⟨a,e,l⟩ := r.silent_unit two hi
    have j := r.pair_out C (send r.F (vecMulVec a r.y) (r.gapInput μ B))
    rw [recover _ r.correct,vecMulVec_mul,gap_off,vecMulVec_zero,map_zero,
      Finset.sum_eq_single_of_mem k (Finset.mem_univ _),send_apply,e,one_mul] at j
    · exact (mul_eq_zero.mp j.symm).resolve_right hk
    intro i _ ik
    by_cases t : i ∈ r.I
    · rw [send_apply,l i t ik,zero_mul,zero_mul]
    by_cases b : pairing (r.F.output i) C = 0
    · rw [b,mul_zero]
    rw [send_apply,gap_active _ B t ((r.node_iff _ _).mp h i t b),mul_zero,zero_mul]
  exact r.gap_active _ hi ((r.node_iff _ _).mp h k hi hk)

theorem node_bound (n40 : n ≤ 40) (two : r.I.card = 2)
    (o : Ordinary r.F r.y) (f : 7 ≤ finrank ℂ r.pairSpace) (μ : ℂ) :
    finrank ℂ (r.nodes μ) ≤ 1 := by
  classical
  let s := Finset.univ.filter fun k => ∃ C ∈ r.nodes μ, pairing (r.F.output k) C ≠ 0
  have a : LinearMap.range (r.gapInput μ) ≤ freeInputs r.F s ⊓ r.U := by
    rintro _ ⟨B,rfl⟩
    refine ⟨?_,r.gap_off μ B⟩
    intro i hi
    obtain ⟨C,hC,nC⟩ := (Finset.mem_filter.mp hi).2
    exact r.gap_seen two hC nC B
  have d := Submodule.finrank_mono a
  rw [LinearMap.finrank_range_of_inj (r.gap_inj μ)] at d
  exact scarce_tests r.correct (by simpa using n40) s
    (o.ten r.g.toFrame.right_ne _ (f.trans d)) (fun C hC i ni =>
    by_contradiction fun z => ni (Finset.mem_filter.mpr ⟨Finset.mem_univ _,C,hC,z⟩))

end Rank41.Radial

#print axioms Rank41.Radial.node_bound
