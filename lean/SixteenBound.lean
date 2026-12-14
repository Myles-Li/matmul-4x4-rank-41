import VaryingColumn
import VisiblePivot

/-! # The paired-input bound in dimension sixteen -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


theorem sixteen_limit (g : r.Covered) (small : finrank ℂ r.simult ≤ 16) :
    finrank ℂ r.pairSpace ≤ 2 * finrank ℂ r.E ∨
      finrank ℂ r.pairSpace ≤ finrank ℂ r.E + 3 := by
  by_cases h : finrank ℂ r.pairSpace ≤ 2 * finrank ℂ r.E
  · exact Or.inl h
  right
  obtain ⟨z,nz,p,avoid⟩ := r.free_column
  have d : finrank ℂ r.cokernel < finrank ℂ r.E := by
    have k := r.dim_cokernel
    omega
  obtain ⟨w,e,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := r.cut z) d)
  have a : r.cut z w = 0 := e
  obtain ⟨b,B,t,y,high⟩ := r.pivot_family g small (r.cut_zero a) nz (r.first_ne nz nw a)
    (r.visible_sees nz p) p
  obtain ⟨c,nc,pr,m⟩ := r.outside_forbidden t.nb y t.phys (avoid _ t.nb t.bz)
  have j := r.transverse_bound g t nc pr m
  exact high.trans (by omega)

end Rank41.Radial

#print axioms Rank41.Radial.sixteen_limit
