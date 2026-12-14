import TwoCohorts

/-! # Excluding the four-row graph with six output errors -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


variable {K : End ℂ V} {v w : V} {c : ℂ}

theorem tail_plane {d : ℂ} (v0 : K v = c • v) (w0 : K w = d • w)
    (nv : v ≠ 0) (nw : w ≠ 0) (cd : c ≠ d) :
    ∃ D : Submodule ℂ V, finrank ℂ D = 2 ∧
      ∀ M : Mat4, M *ᵥ v = 0 → M *ᵥ w = 0 → rowSpace M ≤ D := by
  let D := ray v ⊔ ray w
  have l : ray v < D := by
    apply lt_of_le_of_ne le_sup_left
    intro t
    obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp (t.ge (Submodule.mem_sup_right (in_ray w)))
    have b : c • w = d • w := by rw [← w0,← e,map_smul,v0,smul_comm]
    rw [← sub_eq_zero,← sub_smul] at b
    exact nw ((smul_eq_zero.mp b).resolve_left (sub_ne_zero.mpr cd))
  have a := Submodule.finrank_lt_finrank_of_lt l
  rw [show finrank ℂ (ray v) = 1 from finrank_span_singleton nv] at a
  have e : finrank ℂ D = 2 := le_antisymm (dim_plane _ _) a
  have t := ann_dim D
  refine ⟨ann D,by omega,?_⟩
  intro M u b z hz
  apply ann_iff.mpr
  have m : D ≤ LinearMap.ker M.mulVecLin := sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr u)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr b)
  exact fun x hx => (row_annihilator M z).mp hz x (m hx)

theorem graph_four (g : r.Strong) (m : n ≤ 40) (two : r.I.card = 2)
    (el : Eligible (entries r.A) (entries r.N))
    (sm : Smooth r.F r.y) (o : Ordinary r.F r.y) (out : Outside (crossWalls r.F) r.y)
    (hh : finrank ℂ r.H = 4) (e : finrank ℂ r.E = 4) (j : finrank ℂ r.J ≤ 6)
    (wide : r.BroadColumns ∨ 7 ≤ finrank ℂ r.pairSpace) : False := by
  have f := r.full_H hh.ge
  have p := r.thin_nodes sm o m two wide
  obtain ⟨K,k⟩ := r.row_action f (r.graph_if_equal (e.trans hh.symm).le)
  have d : finrank ℂ r.J ≤ finrank ℂ r.E + 2 := by omega
  have l := r.roots_simple g.cov f k p d sm wide
  obtain ⟨a,b,c,t,ab,ac,at',bc,bt,ct,mb,mc,mt,ha,hb,hc,ht⟩ := r.four_spectra K l
    (fun _ _ _ nz root => r.no_chain g.cov f k d nz root)
  obtain ⟨u,u0⟩ := ha.exists_hasEigenvector
  obtain ⟨v,v0⟩ := hb.exists_hasEigenvector
  obtain ⟨w,w0⟩ := hc.exists_hasEigenvector
  obtain ⟨z,z0⟩ := ht.exists_hasEigenvector
  obtain ⟨D,dD,dz⟩ := tail_plane w0.apply_eq_smul z0.apply_eq_smul w0.2 z0.2 ct
  obtain ⟨x,nx,X⟩ := r.chosen_normal g.cov f k d u0.apply_eq_smul
  obtain ⟨y,ny,Y⟩ := r.chosen_normal g.cov f k d v0.apply_eq_smul
  have A := r.test_three g.cov f k p u0.apply_eq_smul u0.2
  have B := r.test_three g.cov f k p v0.apply_eq_smul v0.2
  refine r.two_cohorts g.cov m el ab nx ny u0.2 v0.2 X Y dD ?_ ?_
  · intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · obtain ⟨q,s⟩ := r.cohort_mem.mp h
      exact dz _ (r.cross_zero g.cov f k d A out u0.apply_eq_smul w0.apply_eq_smul ac mc q s) (r.cross_zero g.cov f k d A out u0.apply_eq_smul z0.apply_eq_smul at' mt q s)
    obtain ⟨q,s⟩ := r.cohort_mem.mp h
    exact dz _ (r.cross_zero g.cov f k d B out v0.apply_eq_smul w0.apply_eq_smul bc mc q s) (r.cross_zero g.cov f k d B out v0.apply_eq_smul z0.apply_eq_smul bt mt q s)
  intro i hi
  obtain ⟨q,s⟩ := r.cohort_mem.mp hi
  exact r.cross_zero g.cov f k d A out u0.apply_eq_smul v0.apply_eq_smul ab mb q s

end Rank41.Radial

#print axioms Rank41.Radial.graph_four
