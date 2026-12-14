import VerticalLine

/-! # The ten-dimensional space of inputs vanishing at a point -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


def stopAt (r : Radial 40) (z : V) := firstSlot r ⊓ LinearMap.ker (atCol z)

namespace Vertical
variable (v : Vertical d)

theorem nz : v.z ≠ 0 := by
  intro e
  have q := v.norm
  rw [e,dotProduct_zero] at q
  exact zero_ne_one q

abbrev input := stopAt r v.z

theorem onto : Function.Surjective ((atCol v.z).domRestrict (firstSlot r)) :=
  Seven.full_column d.eligible v.z v.nz

theorem input_dim : finrank ℂ v.input = 10 := by
  have e := Twv.balance (firstSlot r) (atCol v.z)
  rw [← LinearMap.range_domRestrict,LinearMap.range_eq_top.mpr v.onto,
    finrank_top,dimV,first_dim] at e
  exact Nat.add_left_cancel e

theorem detector {j : V} (n : j ≠ 0) :
    ∃ i ∉ r.I, r.F.right i (vecMulVec v.z j) ≠ 0 := by
  by_contra! k
  apply vecMulVec_ne_zero v.nz n
  apply Slc.record_inj r
  rw [map_zero]
  funext i
  change ev r.F r.i r.j _ i = 0
  have t : ({r.i,r.j} : Finset (Fin 40)) = r.I :=
    Finset.eq_of_subset_of_card_le r.ij_subset (r.ij_size.symm ▸ d.two.le)
  rw [ev]
  split
  · rfl
  next p => exact k i (by rw [← t];simpa using p)

theorem at_pure {s : Datum 40} {w : Words 40} (p : Carries r.F r.i r.j (rowTerm v.z s) w)
    {M : Mat4} (k : M ∈ v.input) :
    Twv.diag r.F M w = Slc.record r.F r.i r.j (vecMulVec v.z (Seven.decodeAt r s M)) := by
  rw [p _ (first_iff.mp k.1),stack_term,show M *ᵥ v.z = 0 from k.2,map_zero,add_zero,
    blocks_term,Seven.decodeAt_eq]
  rfl

theorem reads {s : Datum 40} {w : Words 40} (p : Carries r.F r.i r.j (rowTerm v.z s) w) :
    Reads r v.z v.input (Seven.decodeAt r s) w := by
  intro i M k n N l
  have u := first_iff.mp k.1
  have j : i ∉ r.I := fun a => n (t.cov _ u.1 u.2 _ (r.silent _ a))
  have e : ¬(i = r.i ∨ i = r.j) := fun a => j (r.ij_subset (by simpa using a))
  have h := congrFun (v.at_pure p l) i
  change _ = ev _ _ _ _ i at h
  rw [ev,if_neg e] at h
  exact h

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.input_dim
#print axioms Rank41.Ten.Vertical.detector
#print axioms Rank41.Ten.Vertical.reads
