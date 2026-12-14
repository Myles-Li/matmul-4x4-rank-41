import VerticalDiagonal

/-! # Cancellation of the two pure corrections -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

structure Witness (v : Vertical d) where
  u : r.pairSpace
  h : u ∈ v.invisible
  n : u ≠ 0
  x : Words 40
  y : Words 40
  l : Words 40
  cx : Carries r.F r.i r.j (rowTerm v.z v.s) x
  cy : Carries r.F r.i r.j (rowTerm v.z v.w) y
  cl : Carries r.F r.i r.j (v.mixed u) l

theorem witness (p : d.Intact) : Nonempty v.Witness := by
  obtain ⟨u,h,n⟩ := v.nonzero p
  obtain ⟨x,g⟩ := ((t.pool_iff _).mp v.ps).1.2.2
  obtain ⟨y,k⟩ := ((t.pool_iff _).mp v.pw).1.2.2
  obtain ⟨l,c⟩ := ((t.pool_iff _).mp (show v.mixed u ∈ t.pool from (v.invisible_iff.mp h).1)).1.2.2
  exact ⟨⟨u,h,n,x,y,l,g,k,c⟩⟩

namespace Witness
variable {v} (w : v.Witness)

def aux (M : Mat4) := Twv.diag r.F M w.l -
  2 • (Twv.diag r.F (v.lift (M *ᵥ rowColumn t d.f w.u)) w.x +
       Twv.diag r.F (v.lift (M *ᵥ rowColumn t d.j w.u)) w.y)

theorem square {M : Mat4} (m : M ∈ firstSlot r) :
    raw r.F M (w.aux M) = 2 • vecMulVec (M *ᵥ v.z) (v.residual w.u M) := by
  have e (a b : V) : vecMulVec (M *ᵥ v.z) (a-b) =
      vecMulVec (M *ᵥ v.z) a - vecMulVec (M *ᵥ v.z) b := map_sub (rowOuter _) a b
  rw [aux,map_sub,map_nsmul,map_add,v.twice (v.invisible_iff.mp w.h).1 w.cl m,
    v.cross v.sx w.cx m,v.cross v.wx w.cy m,v.residual_at,e,e]
  abel

def q := (v.residual w.u).comp v.lift

theorem q_eq {M : Mat4} (m : M ∈ firstSlot r) : v.residual w.u M = w.q (M *ᵥ v.z) := by
  apply sub_eq_zero.mp
  rw [q,LinearMap.comp_apply,← map_sub]
  refine (v.invisible_iff.mp w.h).2 _ ⟨(firstSlot r).sub_mem m (v.lift_mem _),?_⟩
  change (M - v.lift (M *ᵥ v.z)) *ᵥ v.z = 0
  rw [sub_mulVec,v.lift_at,sub_self]

theorem q_ne : w.q ≠ 0 := by
  intro z
  have e (a : V) (m : OpenSlot r.F r.i r.j (vecMulVec a r.y)) : t.R (vecMulVec a r.y) w.u = 0 := by
    rw [← v.radial,w.q_eq (first_iff.mpr m),z,LinearMap.zero_apply]
  apply w.n
  apply t.row_inj
  rw [map_zero]
  exact Prod.ext (e _ (Slc.X_open r)) (e _ (Slc.P_open r))

end Witness
end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.Witness.square
#print axioms Rank41.Ten.Vertical.Witness.q_ne
