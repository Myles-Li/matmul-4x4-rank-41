import NineCut

/-! # The mixed quadratic identity for a first variation -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


open Motion
variable {U : Tensor 40}

theorem stack_sum (M N : Mat4) (U : Tensor 40) :
    stack (M+N) U = stack M U + stack N U := by
  simp only [stack,add_mulVec,map_add,Finset.sum_add_distrib]

namespace Section
variable (d : Section r s t)
include d

theorem response {z : Datum 40} (p : Legal r.F r.i r.j z)
    (l : pulse 40 r.y z = 0) (k : pulse 40 (axis0 r) z = 0) (a : V) (x : T) :
    Twv.raw r.F (first r x) (z.1 a) = vecMulVec a (decodeRow r.F (first r x) z) := by
  rw [p.2.2.2 _ (d.allowed x),d.eq,map_add,pulse_zero k,pulse_zero l,add_zero,add_zero]

theorem square (u : localSpace r) {b : V} (e : U r.y = model t u b)
    (h : U (axis0 r) = 0) {v : Words 40} (p : Carries r.F r.i r.j U v) (x y : T) :
    Twv.raw r.F (first r x) (diag r.F (first r y) v) =
      vecMulVec (tailVector r x) (decodeRow r.F (first r y) (model t u b)) +
      vecMulVec (tailVector r y) (decodeRow r.F (first r x) (model t u b)) := by
  have q := t.field_ok d.chart.chosen.two u.val
  have l : pulse 40 r.y (model t u b) = 0 := by rw [model,q.switch,t.field_y,map_zero]
  have k : pulse 40 (axis0 r) (model t u b) = 0 := by
    rw [model,q.switch,show t.field u.val (axis0 r) = 0 from model_zero t u,map_zero]
  have j : stack (first r y) U = (model t u b).1 (tailVector r y) := by
    rw [d.eq,stack_sum,stack_outer,stack_outer,h,e];simp
  rw [p _ (d.allowed y),map_add,raw_ev r.correct (d.allowed x),j,
    d.response (q.1 b) l k,d.eq x,Matrix.add_mul,vecMulVec_mul,vecMulVec_mul,
    blocks_row,blocks_row,h,e,← readAt_eq,map_zero,vecMulVec_zero,zero_add]

end Section

end Rank41.Nine

#print axioms Rank41.Nine.Section.response
#print axioms Rank41.Nine.Section.square
