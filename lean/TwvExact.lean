import TwvZero

/-! # The exact kernel of radial evaluation -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


open Rank41.Slc

theorem vanish_form {P : Mat4 →ₗ[ℂ] Mat4} (h : ∀ x c, P (vecMulVec x c) = 0)
    (M : Mat4) : P M = 0 := by
  induction M using Matrix.induction_on with
  | h_add X Y i j => rw [map_add,i,j,zero_add]
  | h_std_basis i j c =>
    have e : Matrix.single i j c = c • vecMulVec (Pi.single i 1) (Pi.single j 1) := by
      rw [unit_outer,Matrix.smul_single,smul_eq_mul,mul_one]
    rw [e,map_smul,h,smul_zero]

theorem legal_ext {s : Datum n} (l : Legal r.F r.i r.j s) (two : r.I.card = 2)
    (sm : finrank ℂ r.simult = 12) (z : pulse n r.y s = 0)
    (x : decodeRow r.F r.X s = 0) (p : decodeRow r.F r.P s = 0) : s = 0 := by
  have d := candidate_eq l two sm z x p
  have k := candidate_zero l two z d
  apply Prod.ext
  · apply LinearMap.ext
    intro a
    have q : physCandidate r s a = 0 := by
      apply Matrix.vecMul_injective
      funext c
      exact (k c 0 a).1.trans (vecMul_zero c).symm
    apply diag_inj r two (l.1 a)
    rw [← (d a).2,q,map_zero]
  apply LinearMap.ext
  intro a
  exact LinearMap.ext (vanish_form (P := s.2 a) (fun x c => (k c x a).2))

def readAt (F : Square ℂ (Fin n)) (M : Mat4) : Datum n →ₗ[ℂ] V where
  toFun := decodeRow F M
  map_add' := decode_add F M
  map_smul' s u := decode_smul F M u s

theorem readAt_eq (F : Square ℂ (Fin n)) (M : Mat4) (s : Datum n) :
    readAt F M s = decodeRow F M s := rfl

theorem datum_sub (s u : Datum n) : s-u = s + (-1 : ℂ) • u :=
  (sub_eq_add_neg s u).trans (congrArg (s+·) (neg_one_smul ℂ u).symm)

theorem read_sub (F : Square ℂ (Fin n)) (M : Mat4) (s u : Datum n) :
    decodeRow F M (s-u) = decodeRow F M s - decodeRow F M u :=
  map_sub (readAt F M) s u

namespace Frame
variable (t : Frame r)

theorem exact_base (two : r.I.card = 2) {s : Datum n} (l : Legal r.F r.i r.j s)
    (z : pulse n r.y s = 0) : ∃ u : r.pairSpace, t.base u = s := by
  obtain ⟨u,x,p⟩ := t.row_onto _ _ (radial_rows l two z)
  refine ⟨u,(sub_eq_zero.mp (legal_ext (s := s - t.base u) ?_ two t.small ?_ ?_ ?_)).symm⟩
  · rw [datum_sub]
    exact l.add ((t.base_legal u).smul _)
  · rw [datum_sub,map_add,z,map_smul,pulse_base,t.read_y,
      map_zero,smul_zero,add_zero]
  · rw [read_sub,t.base_decode,t.core_y,x,sub_self]
  · rw [read_sub,t.base_decode,t.core_y,p,sub_self]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.exact_base
