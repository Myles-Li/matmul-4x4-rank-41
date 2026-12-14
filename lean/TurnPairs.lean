import TurnMirror

/-! # Paired inputs under a change of basis -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {r s : Radial n} {t : ℂ} (k : r.Turn s t)
include k


theorem Turn.reverse : s.Turn r (-t) := by
  refine ⟨k.F.symm,k.i.symm,k.j.symm,?_,k.y.symm,k.p.symm,k.I.symm⟩
  simp only [k.x,k.p,step,neg_smul,add_neg_cancel_right]

theorem Turn.P : s.P = r.P := by rw [Radial.P,k.p,k.y]

theorem Turn.X : s.X = r.X + t • r.P := by
  rw [Radial.X,k.x,k.y,step,add_vecMulVec,smul_vecMulVec]

theorem Turn.word (C : Mat4) :
    send s.F s.X C = send r.F r.X C + t • send r.F r.P C := by
  funext i
  rw [k.F,k.X,send_apply,Pi.add_apply,Pi.smul_apply,send_apply,send_apply,map_add,
    map_smul,smul_eq_mul,smul_eq_mul,add_mul,mul_assoc]

theorem Turn.forward {B C : Mat4} (e : send r.F r.X C = send r.F r.P B) :
    send s.F s.X C = send s.F s.P (B + t • C) := by
  rw [k.word,k.P,k.F,map_add,map_smul,e]

theorem Turn.backward {B C : Mat4} (e : send s.F s.X C = send s.F s.P B) :
    send r.F r.X C = send r.F r.P (B - t • C) := by
  simpa only [neg_smul,sub_eq_add_neg] using k.reverse.forward e

theorem Turn.f_le : finrank ℂ r.pairSpace ≤ finrank ℂ s.pairSpace := by
  let L := r.pairSpace.subtype + t • r.mate
  have h (B : r.pairSpace) : L B ∈ s.pairSpace := (s.pair_mem _).mpr
    ⟨_,k.forward (r.mate_eq B)⟩
  let K := L.codRestrict s.pairSpace h
  apply LinearMap.finrank_le_finrank_of_injective (f := K)
  intro a b u
  have e : a.val + t • r.mate a = b.val + t • r.mate b := congrArg Subtype.val u
  have h' := k.forward (r.mate_eq a)
  rw [e,← k.forward (r.mate_eq b)] at h'
  rw [s.xinj h'] at e
  exact Subtype.ext (add_right_cancel e)

theorem Turn.f_eq : finrank ℂ r.pairSpace = finrank ℂ s.pairSpace :=
  le_antisymm k.f_le k.reverse.f_le

end Rank41.Radial

#print axioms Rank41.Radial.Turn.f_eq
