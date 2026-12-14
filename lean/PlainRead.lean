import PlainOff

/-! # Recovery of all columns from a diagonal reading -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


namespace Frame
variable (t : Frame r)

local instance (t : Frame r) : AddCommGroup t.blank :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance (t : Frame r) : AddCommGroup t.nullRows :=
  Module.addCommMonoidToAddCommGroup ℂ


theorem plain_read {M : Mat4} (m : M ∈ t.fixedKernel)
    {T : t.blank} {w : Words 40} (p : Carries r.F r.i r.j T.val w)
    (k : ∀ e, M *ᵥ t.readColumn e T = 0) : diag r.F M w = 0 := by
  rw [p _ (first_iff.mp m.1),t.blocks_off m,t.stack_off k,add_zero]
  exact map_zero (Slc.record r.F r.i r.j)

theorem plain_back {M : Mat4} (m : M ∈ t.fixedKernel)
    {T : t.blank} {w : Words 40} (p : Carries r.F r.i r.j T.val w)
    (k : diag r.F M w = 0) :
    ∀ e, M *ᵥ t.readColumn e T = 0 := by
  apply (t.pieces_off T M).mpr
  intro v
  have h (N : Mat4) (n : N ∈ firstSlot r) :
      t.coreRow N (t.pieces T (vecMul v M)).val = 0 := by
    have q := t.word_square p m.1 n
    rw [product_filter,k,map_zero,t.blocks_off m,Matrix.mul_zero,add_zero] at q
    rw [← t.base_decode,t.piece_base,← blocks_row,vecMul_vecMul,← q,vecMul_zero]
  apply Subtype.ext
  apply t.row_inj
  change _ = ((t.R r.X).prod (t.R r.P)) 0
  rw [map_zero]
  have z := h r.X (first_iff.mpr (Slc.X_open r))
  have u := h r.P (first_iff.mpr (Slc.P_open r))
  unfold Radial.X at z
  unfold Radial.P at u
  rw [t.core_y] at z u
  exact Prod.ext z u

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.plain_back
