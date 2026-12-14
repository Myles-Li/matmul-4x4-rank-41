import VerticalLift

/-! # The residual word identity on the common kernel of the pure rows -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d) {u : r.pairSpace} {x y l : Words 40} {M : Mat4}

theorem pure_lift {s : Datum 40} (p : Carries r.F r.i r.j (rowTerm v.z s) x) (a : V) :
    Twv.diag r.F (v.lift a) x =
      Slc.record r.F r.i r.j (vecMulVec v.z (decodeRow r.F (v.lift a) s)) + s.1 a := by
  rw [p _ (first_iff.mp (v.lift_mem _)),stack_term,v.lift_at,blocks_term];rfl

theorem mixed_eq (c : Carries r.F r.i r.j (v.mixed u) l) (p : M ∈ v.input)
    (a : Seven.decodeAt r v.s M = 0) (b : Seven.decodeAt r v.w M = 0) :
    Twv.diag r.F M l = Slc.record r.F r.i r.j (vecMulVec v.z (decodeRow r.F M (t.base u))) +
      (v.s.1 (M *ᵥ rowColumn t d.f u) + v.w.1 (M *ᵥ rowColumn t d.j u)) := by
  rw [c _ (first_iff.mp p.1)]
  change ev _ _ _ (blocks _ M (rowTerm v.z (t.base u) + rowTerm (rowColumn t d.f u) v.s +
    rowTerm (rowColumn t d.j u) v.w)) + stack M (rowTerm v.z (t.base u) +
    rowTerm (rowColumn t d.f u) v.s + rowTerm (rowColumn t d.j u) v.w) = _
  rw [Seven.decodeAt_eq] at a b
  rw [stack_add,stack_add,stack_term,stack_term,stack_term,show M *ᵥ v.z = 0 from p.2,
    map_zero,zero_add,block_add,block_add,blocks_term,blocks_term,blocks_term,a,b,
    vecMulVec_zero,vecMulVec_zero,add_zero,add_zero]
  rfl

theorem relation (c : Carries r.F r.i r.j (v.mixed u) l)
    (h : Carries r.F r.i r.j (rowTerm v.z v.s) x)
    (k : Carries r.F r.i r.j (rowTerm v.z v.w) y) (p : M ∈ v.input)
    (a : Seven.decodeAt r v.s M = 0) (b : Seven.decodeAt r v.w M = 0) :
    Twv.diag r.F M l =
      Slc.record r.F r.i r.j (vecMulVec v.z (v.residual u M)) +
      Twv.diag r.F (v.lift (M *ᵥ rowColumn t d.f u)) x +
      Twv.diag r.F (v.lift (M *ᵥ rowColumn t d.j u)) y := by
  rw [v.mixed_eq c p a b,v.pure_lift h,v.pure_lift k,v.residual_at]
  have e (a b : V) : vecMulVec v.z (a-b) = vecMulVec v.z a - vecMulVec v.z b :=
    map_sub (rowOuter v.z) a b
  rw [e,e,map_sub,map_sub]
  abel

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.relation
