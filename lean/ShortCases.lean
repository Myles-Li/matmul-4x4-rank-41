import LowTwins
import BndExclusion
import TwvTwo

/-! # Reduction to the small cases after the two-parameter comparison -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


variable {r s : Radial 40}

structure Short (r s : Radial 40) : Prop extends r.Twin s where
  chosen : r.Selected
  other : s.Selected
  broad : r.BroadColumns
  small : finrank ℂ r.simult ≤ 15
  opp : finrank ℂ s.simult ≤ 15

theorem Short.no (k : r.Short s) : ¬r.HasPair :=
  r.no_pair k.chosen.reg k.front.cov (by decide) k.small

theorem Short.reverse (k : r.Short s) (x : finrank ℂ r.Q ≤ 4) :
    finrank ℂ r.G ≤ finrank ℂ r.Q :=
  r.reverse_small k.toMirror k.other.reg (by decide) k.opp x

/-- The dimension of the span of the row pairs that actually occur. -/
abbrev actualRows (r : Radial 40) : Submodule ℂ r.E :=
  ⨆ b, LinearMap.range (r.slice b)

inductive SmallCases (a e h f c g : ℕ) : Prop
  | fourteen (d : a = 14) (large : e+2 ≤ f)
  | thirteen (d : a = 13) (x : 3 ≤ e) (y : e ≤ 4) (j : f = e+1) (k : g = c)
  | five (d : a = 12) (x : e = 5) (y : h = 3) (j : f = e) (k : g = c)
  | middle (d : a = 12) (x : 3 ≤ e) (y : e ≤ 4) (j : f = e) (k : g = c)

set_option maxHeartbeats 900000 in
theorem Limits.classify {b : Prop} {e h f j c g z a : ℕ} (l : Limits b e h f j c g z a)
    (full : b) (low : a ≤ 15) (reverse : c ≤ 4 → g ≤ c)
    (plane : a = 12 → f ≤ e) (two : a = 12 → f = 2 → e = 2 → False)
    (four : h = 4 → 5 ≤ e → f ≤ 6 → c ≤ g → 3 ≤ g → False) :
    SmallCases a e h f c g := by
  obtain ⟨dh,dj,da,dc,de,pv,pin,dg,_,tight,sat,na,_,_,_,_,few,small⟩ := l
  have pe : 0 < e := by omega
  have pair := few low pe
  have cut : e + 2*z < j ∨ (h ≤ z ∧ f ≤ 3*z) := by
    by_cases q : j ≤ e + 2*z
    · exact Or.inr ⟨na q full,sat q⟩
    exact Or.inl (by omega)
  have le5 : e ≤ 5 := by omega
  have le14 : a ≤ 14 := by
    by_contra! bad
    have := reverse (by omega)
    omega
  by_cases a14 : a = 14
  · apply SmallCases.fourteen a14
    by_contra! bad
    have := reverse (by omega)
    omega
  have b := small (by omega)
  have c0 := reverse (by omega)
  by_cases a13 : a = 13
  · have y : e ≤ 4 := by
      by_contra! bad
      apply four <;> omega
    exact SmallCases.thirteen a13 (by omega) y (by omega) (by omega)
  have a12 : a = 12 := by omega
  have t := plane a12
  have lo3 : 3 ≤ e := by
    by_contra! bad
    apply two a12 <;> omega
  by_cases y : e ≤ 4
  · exact SmallCases.middle a12 lo3 y (by omega) (by omega)
  have hh : h = 3 := by
    by_contra! bad
    apply four <;> omega
  exact SmallCases.five a12 (by omega) hh (by omega) (by omega)

theorem Short.cases (k : r.Short s)
    (plane : finrank ℂ r.simult = 12 → finrank ℂ r.pairSpace ≤ finrank ℂ r.actualRows) :
    SmallCases (finrank ℂ r.simult) (finrank ℂ r.E) (finrank ℂ r.H)
      (finrank ℂ r.pairSpace) (finrank ℂ r.Q) (finrank ℂ r.G) := by
  apply k.chosen.limits.classify k.broad k.small k.reverse
  · exact fun d => (plane d).trans (Submodule.finrank_le _)
  · exact Twv.no_two r (by decide) k.front.cov k.no k.chosen.eligible
  · exact fun h e f g y => k.toTwin.no_five k.chosen k.other k.broad h e f g y k.small

theorem Short.full_rows (r : Radial 40)
    (plane : finrank ℂ r.pairSpace ≤ finrank ℂ r.actualRows)
    (eq : finrank ℂ r.pairSpace = finrank ℂ r.E) : r.actualRows = ⊤ :=
  Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (eq.ge.trans plane))

end Rank41.Radial

#print axioms Rank41.Radial.Short.cases
