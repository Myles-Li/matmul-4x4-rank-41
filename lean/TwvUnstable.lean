import TwvNoStable

/-! # The four surviving kinds of normalized system -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}

namespace Frame

inductive Unstable (t : Frame r) : Prop
  | seven (k : finrank ℂ (LinearMap.ker t.res) = 2) (g : finrank ℂ t.live = 1)
      (z : t.nullRows = ⊥) (d : ∃ f, t.Seven f)
  | nine (k : finrank ℂ (LinearMap.ker t.res) = 3) (g : finrank ℂ t.live = 1)
      (z : finrank ℂ t.nullRows = 1) (d : ∃ f, t.Displays f 9) (dim : finrank ℂ r.pairSpace = 4)
  | blank (k : finrank ℂ (LinearMap.ker t.res) = 3) (g : finrank ℂ t.live = 1)
      (z : finrank ℂ t.nullRows = 2) (d : 3 ≤ finrank ℂ t.blank) (dim : finrank ℂ r.pairSpace = 4)
  | ten (k : finrank ℂ (LinearMap.ker t.res) = 2) (g : finrank ℂ t.live = 2)
      (z : t.nullRows = ⊥) (d : finrank ℂ t.pool = 10) (dim : finrank ℂ r.pairSpace = 4)

variable (t : Frame r)

theorem unstable {v : Radial 40} (a : r.FinalChart v)
    (pos : 0 < finrank ℂ r.pairSpace) (small : finrank ℂ r.pairSpace ≤ 4) :
    t.Closed ∧ t.Unstable := by
  have no := Column.no_column r a.chosen.two a.chosen.eligible
  obtain ⟨cl,h⟩ := t.alternatives (by decide) a.chosen.two a.no a.chosen.eligible
    a.slots.2.2 no pos small
  refine ⟨cl,?_⟩
  have p := t.dim_piece.le.trans t.piece.finrank_le
  cases h with
  | stable l s _ =>
    exact (t.no_stable a.front a.chosen.two a.no a.slots.2.2 a.broad no small cl l s).elim
  | seven k g z d => exact .seven k g z d
  | nine k g z d => exact .nine k g z d (by omega)
  | blank k g z d => exact .blank k g z d (by omega)
  | ten k g z d => exact .ten k g z d (by omega)

theorem only_seven {v : Radial 40} (a : r.FinalChart v) (d : finrank ℂ r.pairSpace = 3) :
    t.Closed ∧ t.nullRows = ⊥ ∧ ∃ f, t.Seven f := by
  obtain ⟨cl,h⟩ := t.unstable a (by omega) (by omega)
  cases h with
  | seven _ _ z q => exact ⟨cl,z,q⟩
  | nine | blank | ten => omega

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.unstable
#print axioms Rank41.Twv.Frame.only_seven
