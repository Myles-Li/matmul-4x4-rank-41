import FinalChart
import ExtnFourteen

/-! # The remaining twelve numerical possibilities -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


inductive Remaining (r : Radial 40) : Prop
  | thirteen (d : finrank ℂ r.simult = 13) (x : 3 ≤ finrank ℂ r.E)
    (y : finrank ℂ r.E ≤ 4) (j : finrank ℂ r.pairSpace = finrank ℂ r.E + 1)
    (k : finrank ℂ r.G = finrank ℂ r.Q) (h : 2 ≤ finrank ℂ r.H)
  | five (d : finrank ℂ r.simult = 12) (x : finrank ℂ r.E = 5)
    (y : finrank ℂ r.H = 3) (j : finrank ℂ r.pairSpace = finrank ℂ r.E)
    (k : finrank ℂ r.G = finrank ℂ r.Q) (l : r.actualRows = ⊤)
  | middle (d : finrank ℂ r.simult = 12) (x : 3 ≤ finrank ℂ r.E)
    (y : finrank ℂ r.E ≤ 4) (j : finrank ℂ r.pairSpace = finrank ℂ r.E)
    (k : finrank ℂ r.G = finrank ℂ r.Q) (h : finrank ℂ r.E - 2 ≤ finrank ℂ r.H)
    (slice : ∃ b, Function.Bijective (r.slice b))

theorem FinalChart.reduce {r s : Radial 40} (a : r.FinalChart s)
    (g : Extn.rankChoice r.F r.y) : r.Remaining := by
  have v := a.chosen.limits.pin
  cases a.list with
  | fourteen d l => exact (Extn.no_fourteen r a.front a.broad a.no g d l).elim
  | thirteen d x y j k => exact .thirteen d x y j k (by omega)
  | five d x y j k => exact .five d x y j k (Short.full_rows r (a.plane d) j)
  | middle d x y j k => exact .middle d x y j k (by omega) (a.normal d j y)

theorem remaining_chart {κ : Type} [Finite κ]
    (P : Square ℂ (Fin 40) → V → Prop) (pP : ∀ F, Selectable (P F))
    (L : Square ℂ (Fin 40) → κ → Submodule ℂ V)
    (F : Square ℂ (Fin 40)) (h : Correct F) :
    ∃ r s : Radial 40, r.FinalChart s ∧ r.Remaining ∧ P r.F r.y ∧ Outside (L r.F) r.y := by
  obtain ⟨r,s,a,⟨w,x⟩,k⟩ := final_chart
    (fun G z => Extn.rankChoice G z ∧ P G z) (fun G => (Extn.select_rank G).and (pP G)) L F h
  exact ⟨r,s,a,a.reduce w,x,k⟩

theorem remaining_of_forty (F : Square ℂ (Fin 40)) (h : Correct F) :
    ∃ r s : Radial 40, r.FinalChart s ∧ r.Remaining := by
  obtain ⟨r,s,k,o,_⟩ := remaining_chart regularSlots slots_open Poles.walls F h
  exact ⟨r,s,k,o⟩

end Rank41.Radial

#print axioms Rank41.Radial.remaining_chart
#print axioms Rank41.Radial.remaining_of_forty
