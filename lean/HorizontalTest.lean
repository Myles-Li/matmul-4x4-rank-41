import HorizontalSpace

/-! # Reading every column of a general section -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


variable {v : V} {w : Words 40} {x : TenSpace}

theorem Chosen.plane (k : Chosen d v b) (n : x ≠ 0)
    (h : d.term x b = 0) (g : d.term x v = 0) :
    d.plane x = Section (perp v) b := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro u m
    have e := (d.plane_iff _ _).mp m
    exact ⟨(dotProduct_comm _ _).trans (e _ g),(dotProduct_comm _ _).trans (e _ h)⟩
  have z := k.good.local_rank x (d.row_inj (by rw [d.row_family,h,map_zero])) n
  rw [k.dim]
  have f := (d.family x).finrank_range_add_finrank_ker
  have a := ann_dim (LinearMap.ker (d.family x))
  rw [dimV] at f
  unfold rk at z
  unfold Chart.plane
  omega

theorem Chosen.tests (k : Chosen d v b) (n : x ≠ 0)
    (h : d.term x b = 0) (g : d.term x v = 0)
    (q : Carries r.F r.i r.j (d.term x) w) : Tests r v w := by
  classical
  let s := Finset.univ.filter fun i => w i ≠ 0
  have e : Section (perp v) b ≤ fixed r s := by
    rw [← k.plane n h g,fixed_iff]
    intro M u
    have y := k.good.covers h q u.1 (N := M) (by
      funext i
      change r.F.left i M * w i = 0
      by_cases n : w i = 0
      · rw [n,mul_zero]
      rw [u.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩),zero_mul])
    exact vanishOn_iff.mpr fun _ a => y a
  intro M m u
  apply fixed_iff.mp (k.fixed_on s e)
  refine ⟨m,fun i l => ?_⟩
  rw [weight_apply] at u
  exact (mul_eq_zero.mp (show r.F.left i M * w i = 0 from congrFun u i)).resolve_right
    (Finset.mem_filter.mp l).2

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.Chosen.plane
#print axioms Rank41.Ten.Horizontal.Chosen.tests
