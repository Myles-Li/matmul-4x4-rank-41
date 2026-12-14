import Transmitting

/-! # Commutation after identifying the two evaluations -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


def LiftsTo (C M D : Mat4) := send r.F r.X D = send r.F M C

theorem commute_lifts {C M N B D : Mat4}
    (a : r.LiftsTo C M B) (b : r.LiftsTo C N D)
    (m : Respects r.F r.X M) (n' : Respects r.F r.X N) : N * B = M * D := by
  rw [← r.decode_x N n' B,← r.decode_x M m D]
  unfold LiftsTo at a b
  rw [a,b,decode_exchange]

theorem Turn.matches {r s : Radial n} {t : ℂ} (k : r.Turn s t) {p : V × V} {z : V}
    (e : p ∈ r.rowPairAt z) :
    send s.F s.X (vecMulVec z p.1) = send r.F r.X (vecMulVec z (shear t p).1) := by
  rw [k.word,← r.rowPairAt_iff.mp e,shear_apply,vecMulVec_add,vecMulVec_smul,map_add,map_smul]

theorem Turn.carry {r s : Radial n} {t : ℂ} (k : r.Turn s t) {p : V × V} {z : V}
    (e : p ∈ r.rowPairAt z) {M D : Mat4} (l : s.LiftsTo (vecMulVec z (shear t p).1) M D)
    (c : Respects s.F s.X M) :
    r.LiftsTo (vecMulVec z p.1) M D := by
  funext i
  have a := congrFun (k.matches e) i
  have b := congrFun (show send s.F s.X D = send s.F M (vecMulVec z (shear t p).1) from l) i
  have h : r.F.left i s.X = 0 → r.F.left i r.X = 0 := by
    intro p
    apply (mem_zeros _ _).mp
    change i ∈ r.I
    rw [← k.I]
    exact (mem_zeros _ _).mpr (by rwa [k.F])
  rw [k.F,send_apply,send_apply] at a b
  rw [send_apply,send_apply]
  by_cases ne : r.F.left i s.X = 0
  · rw [h ne,show r.F.left i M = 0 from by rw [k.F] at c; exact c i ne,zero_mul,zero_mul]
  apply mul_left_cancel₀ ne
  linear_combination r.F.left i r.X * b - r.F.left i M * a

theorem Turn.kept {r s : Radial n} {t : ℂ} (k : r.Turn s t) {M : Mat4}
    (c : Respects s.F s.X M) : Respects r.F r.X M := by
  intro i hi
  rw [← k.F]
  apply c
  apply (mem_zeros _ _).mp
  change i ∈ s.I
  rw [k.I]
  exact (mem_zeros _ _).mpr hi

def onTangent (v w : V) : Mat4 := vecMulVec r.y v + vecMulVec w r.x

theorem onTangent_P : trMat r.P = r.onTangent r.p 0 := by
  rw [P,tr_outer,onTangent,zero_vecMulVec,add_zero]

theorem onTangent_dir (w : V) : trMat (r.dir w) = r.onTangent (r.move w) w := by
  rw [Radial.dir,tangent,map_add,tr_outer,tr_outer]
  rfl

theorem Mirror.keep {r s : Radial n} (m : r.Mirror s) {L : Mat4} (p : Respects r.F r.X L) :
    Respects s.F s.X (trMat L) := by
  intro i hi
  rw [m.left]
  apply p
  rwa [m.left,X,m.sx,m.sy,tr_outer] at hi

theorem silent_lift {C M D : Mat4} (a : r.LiftsTo C M D) (h : M * C = 0) :
    vecMul r.y D = 0 := by
  unfold LiftsTo at a
  have e := congrArg (out r.F) a
  rw [recover _ r.correct,recover _ r.correct,h,X,vecMulVec_mul,vecMulVec_eq_zero] at e
  exact e.resolve_left r.g.toFrame.left_ne

end Rank41.Radial

#print axioms Rank41.Radial.commute_lifts
#print axioms Rank41.Radial.Turn.carry
