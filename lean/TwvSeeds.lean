import TwvEmbed

/-! # The local paired rows give compatible tensors -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}

namespace Frame
variable (t : Frame r)


open Rank41.Slc

def field (u : r.pairSpace) : Tensor n := t.base.comp (t.A.flip u)

theorem field_eq (u : r.pairSpace) (c : V) : t.field u c = t.base (t.A c u) := rfl

theorem field_y (u : r.pairSpace) : t.field u r.y = 0 := by
  rw [t.field_eq,t.read_y,map_zero]

theorem field_b (u : r.pairSpace) : t.field u t.b = t.base u := by
  rw [t.field_eq,t.normalized]

theorem field_blocks (M : Mat4) (u : r.pairSpace) :
    blocks r.F M (t.field u) = t.phys (t.coreRow M) u := by
  ext k j
  change decodeRow r.F M (t.field u (Pi.single k 1)) j = _
  rw [t.field_eq,t.base_decode,← t.phys_row]
  simp

theorem field_stack (M : Mat4) (u : r.pairSpace) :
    stack M (t.field u) = strip r (t.spin u M) := by
  rw [t.spin_eq,map_sum]
  rfl

theorem field_carried (two : r.I.card = 2) (u : r.pairSpace) :
    Carries r.F r.i r.j (t.field u) (divide r u.val) := by
  intro M h
  rw [← strip_pack,t.core_word h,map_add,strip_phys two,t.field_blocks,t.field_stack]

theorem field_ok (two : r.I.card = 2) (u : r.pairSpace) :
    Compatible r.F r.i r.j (t.field u) := by
  refine ⟨fun _ => t.base_legal _,?_,_,t.field_carried two u⟩
  intro c d x a
  have z := t.residual_comm x a d c u
  rw [t.comm_apply,map_sub,sub_eq_zero] at z
  rw [t.field_eq,t.field_eq,t.base_snd,t.base_snd,t.corr_outer,t.corr_outer,z]

theorem field_lifts (two : r.I.card = 2) (m : Wide r.F r.y) (u : r.pairSpace) :
    ∃ U, Compatible r.F r.i r.j U ∧ U r.y = t.base u ∧
      ∃ L, Compatible r.F r.i r.j L ∧ L r.y = U t.b := by
  simpa only [t.field_b] using m.lifts (t.field_ok two u) (t.field_y u) t.b

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.field_ok
#print axioms Rank41.Twv.Frame.field_lifts
