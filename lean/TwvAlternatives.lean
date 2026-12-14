import Remaining
import TwvSize
import TwvSeven
import ColConclusion
import TwvClosed

/-! # Five alternatives for the normalized system -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence

open Rank41.Radial
variable {n : ℕ} {r : Radial n}
open CoefficientRankSum RectangularCompletion


namespace Frame

inductive Alternative (t : Frame r) : Prop
  | stable (lo : 3 ≤ finrank ℂ (LinearMap.ker t.res)) (st : t.Stable)
      (bl : t.blank = t.pool)
  | seven (k : finrank ℂ (LinearMap.ker t.res) = 2) (g : finrank ℂ t.live = 1)
      (z : t.nullRows = ⊥) (d : ∃ f, t.Seven f)
  | nine (k : finrank ℂ (LinearMap.ker t.res) = 3) (g : finrank ℂ t.live = 1)
      (z : finrank ℂ t.nullRows = 1) (d : ∃ f, t.Displays f 9)
  | blank (k : finrank ℂ (LinearMap.ker t.res) = 3) (g : finrank ℂ t.live = 1)
      (z : finrank ℂ t.nullRows = 2) (d : 3 ≤ finrank ℂ t.blank)
  | ten (k : finrank ℂ (LinearMap.ker t.res) = 2) (g : finrank ℂ t.live = 2)
      (z : t.nullRows = ⊥) (d : finrank ℂ t.pool = 10)

private theorem numbers {k g d v p : ℕ} (x : g + k = d) (y : d ≤ 4)
    (l : 2 ≤ k) (a : g ≠ 0) (b : v = g + d) (c : p = v + d) :
    (k = 2 ∧ g = 1) ∨ (k = 2 ∧ g = 2 ∧ p = 10) ∨ (k = 3 ∧ g = 1) := by omega

theorem nonstable (t : Frame r) (size : n ≤ 40)
    (two : r.I.card = 2) (no : ¬ r.HasPair) (e : Eligible (entries r.A) (entries r.N))
    (wide : Wide r.F r.y) (h : NoColumn r)
    (pos : 0 < finrank ℂ r.pairSpace) (small : finrank ℂ r.pairSpace ≤ 4)
    (cl : t.Closed) (g : finrank ℂ t.live ≠ 0) : t.Alternative := by
  have x := t.dim_piece
  have y := t.piece.finrank_le
  have l := t.min_flat no pos
  have zz := t.no_null size two no e wide h
  rcases numbers x (y.trans small) l g (t.dim_slice two wide) (t.dim_pool two wide cl) with
    ⟨k,b⟩ | ⟨k,b,d⟩ | ⟨m,b⟩
  · exact .seven k b (zz k) (t.seven two wide cl no h b k (zz k))
  · exact .ten k b (zz k) d
  rcases t.null_lower two wide cl b m with u|u
  · exact .nine m b u (t.display two wide cl h b u (by decide) m)
  exact .blank m b u (t.blank_three two wide cl b m u)


private theorem greaterTwo {k : ℕ} (a : 2 ≤ k) (b : k ≠ 2) : 3 ≤ k := by omega

theorem unchanged (t : Frame r) (size : n ≤ 40)
    (two : r.I.card = 2) (no : ¬ r.HasPair) (e : Eligible (entries r.A) (entries r.N))
    (wide : Wide r.F r.y) (pos : 0 < finrank ℂ r.pairSpace)
    (z : t.live = ⊥) : t.Alternative :=
  let st := t.stable_iff.mpr z
  Alternative.stable (greaterTwo (t.min_flat no pos) (t.no_band size two no e wide st))
    st (t.stable_null two z).2

theorem alternatives (t : Frame r) (size : n ≤ 40)
    (two : r.I.card = 2) (no : ¬ r.HasPair) (e : Eligible (entries r.A) (entries r.N))
    (wide : Wide r.F r.y) (h : NoColumn r)
    (pos : 0 < finrank ℂ r.pairSpace) (small : finrank ℂ r.pairSpace ≤ 4) :
    t.Closed ∧ t.Alternative := by
  have cl := t.closed size two no e wide h pos small
  exact And.intro cl ((Classical.em (t.live = ⊥)).elim
    (t.unchanged size two no e wide pos)
    (fun z => t.nonstable size two no e wide h pos small cl
      (positive_sub z).ne'))

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.alternatives
