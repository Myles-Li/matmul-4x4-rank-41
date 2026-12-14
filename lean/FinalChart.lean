import ShortCases
import PolesBound
import SlcConclusion
import TwvWide

/-! # A choice of parameters satisfying all the general-plane restrictions -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


variable {r s : Radial 40}

def regularSlots (F : Square ℂ (Fin 40)) (v : V) :=
  Poles.initial F v ∧ Slc.Generic F v ∧ Twv.Wide F v

theorem slots_open (F : Square ℂ (Fin 40)) : Selectable (regularSlots F) :=
  (Poles.selectable F).and ((Slc.selectable F).and (Twv.wide_selectable F))

structure FinalChart (r s : Radial 40) : Prop extends r.Short s where
  slots : regularSlots r.F r.y
  walls : Outside (Poles.walls r.F) r.y

theorem FinalChart.plane (k : r.FinalChart s) (sm : finrank ℂ r.simult = 12) :
    finrank ℂ r.pairSpace ≤ finrank ℂ r.actualRows :=
  Poles.actual_le k.chosen k.no sm k.slots.1 k.walls

theorem FinalChart.list (k : r.FinalChart s) :
    SmallCases (finrank ℂ r.simult) (finrank ℂ r.E) (finrank ℂ r.H)
      (finrank ℂ r.pairSpace) (finrank ℂ r.Q) (finrank ℂ r.G) :=
  k.toShort.cases k.plane

theorem FinalChart.normal (k : r.FinalChart s) (d : finrank ℂ r.simult = 12)
    (j : finrank ℂ r.pairSpace = finrank ℂ r.E) (y : finrank ℂ r.E ≤ 4) :
    ∃ b : V, Function.Bijective (r.slice b) :=
  Slc.bijective r k.chosen k.slots.2.1 k.no d j (j.le.trans y) (Short.full_rows r (k.plane d) j)

theorem final_chart {κ : Type} [Finite κ]
    (P : Square ℂ (Fin 40) → V → Prop) (pP : ∀ F, Selectable (P F))
    (L : Square ℂ (Fin 40) → κ → Submodule ℂ V)
    (F : Square ℂ (Fin 40)) (h : Correct F) :
    ∃ r s : Radial 40, r.FinalChart s ∧ P r.F r.y ∧ Outside (L r.F) r.y := by
  obtain ⟨r,s,m,o,p,f,d,e,⟨a,x⟩,_,k,_⟩ := low_twins
    (fun G z => regularSlots G z ∧ P G z) (fun G => (slots_open G).and (pP G))
    (fun G => Sum.elim (Poles.walls G) (L G)) F h
  exact ⟨r,s,⟨⟨m,o,p,f,d,e⟩,a,fun i => k (.inl i)⟩,x,fun i => k (.inr i)⟩

theorem cases_of_forty (F : Square ℂ (Fin 40)) (h : Correct F) :
    ∃ r s : Radial 40, r.FinalChart s ∧
      SmallCases (finrank ℂ r.simult) (finrank ℂ r.E) (finrank ℂ r.H)
        (finrank ℂ r.pairSpace) (finrank ℂ r.Q) (finrank ℂ r.G) := by
  obtain ⟨r,s,k,_⟩ := final_chart regularSlots slots_open Poles.walls F h
  exact ⟨r,s,k,k.list⟩

end Rank41.Radial

#print axioms Rank41.Radial.final_chart
#print axioms Rank41.Radial.FinalChart.normal
#print axioms Rank41.Radial.cases_of_forty
