import TightProjection

/-! # A sharp restriction at equality in the vertical dimension count -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


theorem W_diagonal (h : r.Tight) (c : ℂ) : r.W ≤ r.diagonal c := by
  intro u hu
  have k := r.E.add_mem (r.W_pair h hu) (r.E.smul_mem c (r.mem_W.mp hu))
  rw [mem_diagonal]
  simpa using k

theorem good_diagonal (g : r.Strong) (h : r.Tight) {c : ℂ} (ne : c ≠ r.exceptional) :
    r.W = r.diagonal c := by
  apply Submodule.eq_of_le_of_finrank_le (r.W_diagonal h _)
  have a := r.dim_diagonal c
  have b := r.dimW
  rw [r.full_delta g h ne,finrank_top] at a
  rw [h.full,finrank_top] at b
  exact (Nat.add_left_cancel (a.trans b.symm)).le

theorem exceptional_all (g : r.Strong) (h : r.Tight) :
    r.diagonal r.exceptional = ⊤ := by
  have s (i : Fin n) (hi : i ∉ r.I) : probe r.obs (r.F.output i) ∈ r.diagonal r.exceptional := by
    have t := r.out_diagonal h hi
    by_cases eq : r.ratio i = r.exceptional
    · rwa [eq] at t
    rw [← r.good_diagonal g h eq] at t
    exact r.W_diagonal h _ t
  apply top_unique
  intro v _
  obtain ⟨w,hw,off⟩ := r.fills (vecMulVec r.d v)
  have a : probe r.obs (out r.F w) ∈ r.diagonal r.exceptional := by
    change probe r.obs (∑ k, w k • r.F.output k) ∈ _
    rw [map_sum]
    apply Submodule.sum_mem
    intro k _
    rw [map_smul]
    by_cases e : k ∈ r.I
    · rw [off k e,zero_smul]; exact Submodule.zero_mem _
    exact Submodule.smul_mem _ _ (s k e)
  rwa [hw,probe_outer,show r.obs r.d = 1 from r.g.ad,one_smul] at a

theorem tight_limit (g : r.Strong) (h : r.Tight) :
    finrank ℂ r.pairSpace ≤ 3 * finrank ℂ r.W := by
  have a := r.dim_diagonal r.exceptional
  rw [r.exceptional_all g h,finrank_top] at a
  have b := r.dimW
  rw [h.full,finrank_top] at b
  have c := r.dim_delta r.exceptional
  omega

end Rank41.Radial

#print axioms Rank41.Radial.tight_limit
