import FiniteSurfaces
import CubNoCross

/-! # Excluding a paired row on every column at sixteen dimensions -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


theorem Rich.noCross {r : Radial 40} (g : r.Rich) (o : Cub.Generic r.F r.y)
    (d : finrank ℂ r.simult = 16) : r.NoCross :=
  by
    intro _ nz _ _ nu nw p q _ m l
    exact Cub.no_cross g o d nz nu nw p q m l

theorem bound_sixteen (r : Radial 40) (g : r.Rich) (o : Cub.Generic r.F r.y)
    (d : finrank ℂ r.simult = 16) :
    finrank ℂ r.pairSpace ≤ 2 * finrank ℂ r.E ∨
      finrank ℂ r.pairSpace ≤ finrank ℂ r.E + 2 := by
  by_contra! bad
  obtain ⟨z,nz,p,avoid⟩ := r.free_column
  have t : finrank ℂ r.cokernel < finrank ℂ r.E := by
    have k := r.dim_cokernel
    omega
  obtain ⟨w,e,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := r.cut z) t)
  have a : r.cut z w = 0 := e
  have m := r.first_ne nz nw a
  have k := r.cut_zero a
  obtain ⟨b,B,h,i,_⟩ := r.forced_normal g d bad.2 (g.noCross o d) nz p
    (r.slotmem.mpr ⟨_,k⟩) m
  exact avoid b h.nb h.bz i

end Rank41.Radial

#print axioms Rank41.Radial.bound_sixteen
