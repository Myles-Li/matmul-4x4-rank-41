import NineReflected

/-! # The reflected test separates the original radial rows -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


theorem same_silent (m : r.Mirror s) : s.I = r.I := by
  ext i
  rw [mem_zeros,mem_zeros,m.left,Radial.X,m.sx,m.sy,tr_outer]

theorem physical (m : r.Mirror s) (c : r.Covered) {w : Words 40} (z : ∀ f ∈ s.S, w ⬝ᵥ f = 0) :
    ∃ B, ∀ M ∈ firstSlot r, Twv.raw r.F M w = M * B := by
  obtain ⟨B,h⟩ := represented m z
  rw [same_silent m] at h
  refine ⟨B,fun M a => ?_⟩
  have e : diag r.F M w = send r.F M B := by
    funext i
    change r.F.left i M * w i = r.F.left i M * r.F.right i B
    by_cases l : i ∈ r.I
    · have u := (first_iff.mp a)
      have f := c M u.1 u.2 i (r.silent i l)
      rw [f,zero_mul,zero_mul]
    rw [h i l]
  rw [Twv.raw,LinearMap.comp_apply,e,recover _ r.correct]

theorem visible (m : r.Mirror s) (t : Twv.Frame r) {u : r.pairSpace}
    (z : ∀ f ∈ s.S, ((t.base u).1 r.x) ⬝ᵥ f = 0) : u = 0 := by
  obtain ⟨B,h⟩ := physical m t.cov z
  have a := h r.X (first_iff.mpr ⟨r.g.ax,r.g.nx⟩)
  have b := h r.P (first_iff.mpr ⟨r.pure.ap,r.pure.np⟩)
  rw [Radial.X,at_outer t _ _ _ (Slc.X_open r),vecMulVec_mul] at a
  rw [Radial.P,at_outer t _ _ _ (Slc.P_open r),vecMulVec_mul] at b
  have k := congrArg (probe r.q) b
  rw [probe_outer,probe_outer,r.pure.qx,zero_smul] at k
  have e := (smul_eq_zero.mp k.symm).resolve_left r.pure.qp
  rw [e,vecMulVec_zero] at a b
  apply t.row_inj
  rw [map_zero]
  exact Prod.ext ((vecMulVec_eq_zero.mp a).resolve_left r.g.toFrame.left_ne)
    ((vecMulVec_eq_zero.mp b).resolve_left r.g.toFrame.left_ne)

end Rank41.Nine

#print axioms Rank41.Nine.visible
