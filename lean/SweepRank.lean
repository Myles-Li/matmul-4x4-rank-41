import SweepFiber

/-! # No nonzero local tensor has rank below two -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


namespace Chart

theorem term_mem (x : TenSpace) : d.term x ∈ t.pool := (d.coefficients x).property

theorem origin_rank {x : TenSpace} (k : d.family x r.y = 0) (n : x ≠ 0) :
    2 ≤ rk (d.family x) := by
  have p : d.term x r.y = 0 := by rw [← d.row_family,k,map_zero]
  obtain ⟨u,e⟩ := t.exact_field d.two ((t.pool_iff _).mp (d.term_mem x)).1 p
  have nu : u ≠ 0 := by
    intro a
    apply n
    apply d.term_inj
    rw [map_zero,← e,a]
    exact map_zero (fieldMap t)
  apply (grid_rank d.no nu).trans
  apply rk_mono
  intro c l
  have v : t.field u c = 0 := by
    rw [e,← d.row_family,LinearMap.mem_ker.mp l,map_zero]
  rw [t.field_eq] at v
  have j := t.base_inj (v.trans (map_zero _).symm)
  change r.slice c u = 0
  rw [← t.read,j,map_zero]

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.origin_rank
