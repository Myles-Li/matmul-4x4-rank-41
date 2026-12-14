import SevenExclusion

/-! # The remaining cases have four or five paired dimensions -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
open Restriction Pencil

inductive LastFour (r : Radial 40) : Prop
  | five (d : finrank ℂ r.simult = 12) (x : finrank ℂ r.E = 5)
    (y : finrank ℂ r.H = 3) (j : finrank ℂ r.pairSpace = finrank ℂ r.E)
    (k : finrank ℂ r.G = finrank ℂ r.Q) (l : r.actualRows = ⊤)
  | four (d : finrank ℂ r.simult = 12) (x : finrank ℂ r.E = 4)
    (j : finrank ℂ r.pairSpace = 4) (k : finrank ℂ r.G = finrank ℂ r.Q)
    (h : 2 ≤ finrank ℂ r.H) (t : Twv.Frame r) (cl : t.Closed) (u : t.Unstable)

theorem Twelve.last {r s : Radial 40} (d : r.Twelve) (a : r.FinalChart s) : r.LastFour := by
  cases d with
  | five d x y j k l => exact .five d x y j k l
  | middle d x y j k h q =>
    obtain ⟨b,l⟩ := q
    let t : Twv.Frame r := ⟨a.front.cov,d,b,l⟩
    have e : finrank ℂ r.pairSpace = 4 := by
      by_contra b
      exact Seven.no_three t a (by omega)
    obtain ⟨cl,w⟩ := t.unstable a (by omega) e.le
    exact .four d (j.symm.trans e) e k (by omega) t cl w

theorem last_chart {κ : Type} [Finite κ]
    (P : Square ℂ (Fin 40) → V → Prop) (pP : ∀ F, Selectable (P F))
    (L : Square ℂ (Fin 40) → κ → Submodule ℂ V)
    (F : Square ℂ (Fin 40)) (h : Correct F) :
    ∃ r s : Radial 40, r.FinalChart s ∧ r.LastFour ∧ P r.F r.y ∧ Outside (L r.F) r.y := by
  obtain ⟨r,s,a,d,q,l⟩ := twelve_chart P pP L F h
  exact ⟨r,s,a,d.last a,q,l⟩

end Rank41.Radial

#print axioms Rank41.Radial.last_chart
