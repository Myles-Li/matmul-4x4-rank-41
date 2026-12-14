import ExtraThirteen
import Remaining

/-! # Reduction to the seven profiles with twelve simultaneous relations -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
open Restriction Pencil

inductive Twelve (r : Radial 40) : Prop
  | five (d : finrank ℂ r.simult = 12) (x : finrank ℂ r.E = 5)
    (y : finrank ℂ r.H = 3) (j : finrank ℂ r.pairSpace = finrank ℂ r.E)
    (k : finrank ℂ r.G = finrank ℂ r.Q) (l : r.actualRows = ⊤)
  | middle (d : finrank ℂ r.simult = 12) (x : 3 ≤ finrank ℂ r.E)
    (y : finrank ℂ r.E ≤ 4) (j : finrank ℂ r.pairSpace = finrank ℂ r.E)
    (k : finrank ℂ r.G = finrank ℂ r.Q) (h : finrank ℂ r.E - 2 ≤ finrank ℂ r.H)
    (slice : ∃ b, Function.Bijective (r.slice b))

theorem twelve_chart {κ : Type} [Finite κ]
    (P : Square ℂ (Fin 40) → V → Prop) (pP : ∀ F, Selectable (P F))
    (L : Square ℂ (Fin 40) → κ → Submodule ℂ V)
    (F : Square ℂ (Fin 40)) (h : Correct F) :
    ∃ r s : Radial 40, r.FinalChart s ∧ r.Twelve ∧ P r.F r.y ∧ Outside (L r.F) r.y := by
  obtain ⟨r,s,a,v,⟨u,g,k,p⟩,w⟩ := remaining_chart
    (fun G z => Extn.rankChoice G z ∧ Extra.simultaneous G z ∧ Extra.Turn.Choice G z ∧ P G z)
    (fun G => (Extn.select_rank G).and ((Extra.select_both G).and
      ((Extra.Turn.selectable G).and (pP G))))
    (fun G => Sum.elim (Minor.walls G) (Sum.elim (Extra.flatWall G)
      (Sum.elim (Extra.fillWall G) (L G)))) F h
  refine ⟨r,s,a,?_,p,fun i => w (.inr (.inr (.inr i)))⟩
  cases v with
  | five d x y j k l => exact .five d x y j k l
  | middle d x y j k z q => exact .middle d x y j k z q
  | thirteen d _ _ j _ z =>
    exact (Extra.no_thirteen a d (Nat.lt_of_succ_le j.ge) z (fun i => w (.inl i))
      (fun i => w (.inr (.inl i))) (fun i => w (.inr (.inr (.inl i)))) u g k).elim

theorem twelve_of_forty (F : Square ℂ (Fin 40)) (h : Correct F) :
    ∃ r s : Radial 40, r.FinalChart s ∧ r.Twelve := by
  obtain ⟨r,s,a,u,_⟩ := twelve_chart regularSlots slots_open Poles.walls F h
  exact ⟨r,s,a,u⟩

end Rank41.Radial

#print axioms Rank41.Radial.twelve_chart
#print axioms Rank41.Radial.twelve_of_forty
