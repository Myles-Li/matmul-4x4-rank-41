import PlainEquality
import PlainFit

/-! # Three uncorrected tensors cannot occupy two rows -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

namespace Frame
open Pencil2 Coordinates

variable {r : Radial 40} (t : Frame r)

local instance (t : Frame r) : AddCommGroup t.blank :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance (t : Frame r) : AddCommGroup t.nullRows :=
  Module.addCommMonoidToAddCommGroup ℂ

theorem no_blank (b : r.BroadColumns) (two : r.I.card = 2) (no : NoColumn r)
    (z : finrank ℂ t.nullRows = 2) (d : 3 ≤ finrank ℂ t.blank) : False := by
  let : FiniteDimensional ℂ t.blank :=
    Module.finite_of_finrank_pos ((by decide : 0 < 3).trans_le d)
  have a := t.pair2 no z d
  obtain ⟨w,h⟩ := t.representation
  obtain ⟨u,k,v,n,m⟩ := t.grid_limit a b two h
  have j := t.unused h n m u
  rw [u] at k
  have l := balance (supportedOff r.I) (t.packing w)
  rw [k] at l
  have e := dim_off r.I
  rw [two,Fintype.card_fin] at e
  have off : finrank ℂ (supportedOff r.I) = 38 := Nat.add_left_cancel (n := 2) e
  rw [off] at l
  have u0 : (30 : ℕ) + 14 ≤ 38 := (Nat.add_le_add_left j 30).trans_eq l
  exact (by decide : ¬ (30 : ℕ) + 14 ≤ 38) u0

theorem nine_or_ten {v : Radial 40} (a : r.FinalChart v) (u : t.Unstable) :
    (finrank ℂ (LinearMap.ker t.res) = 3 ∧ finrank ℂ t.live = 1 ∧
      finrank ℂ t.nullRows = 1 ∧ ∃ f, t.Displays f 9) ∨
    (finrank ℂ (LinearMap.ker t.res) = 2 ∧ finrank ℂ t.live = 2 ∧
      t.nullRows = ⊥ ∧ finrank ℂ t.pool = 10) := by
  cases u with
  | seven _ _ _ d =>
    obtain ⟨_,q⟩ := d
    exact (Seven.no_seven q a.chosen.two a.chosen.eligible).elim
  | blank _ _ z d _ =>
    exact (t.no_blank a.broad a.chosen.two
      (Column.no_column r a.chosen.two a.chosen.eligible) z d).elim
  | nine k g z d _ => exact Or.inl ⟨k,g,z,d⟩
  | ten k g z d _ => exact Or.inr ⟨k,g,z,d⟩

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.no_blank
#print axioms Rank41.Twv.Frame.nine_or_ten
