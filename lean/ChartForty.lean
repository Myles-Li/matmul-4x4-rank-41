import Active38
import GraphThree
import GraphFour

/-! # A chart satisfying the graph exclusions in both directions -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


open CoefficientRankSum RectangularCompletion
open scoped Matrix.Norms.Elementwise

structure Rich : Prop extends r.RegularData where
  two : r.I.card = 2
  eligible : Eligible (entries r.A) (entries r.N)
  ordinary : Ordinary r.F r.y
  groups : Outside (graphWalls r.F) r.y
  crosses : Outside (crossWalls r.F) r.y

theorem Mirror.eligible {r s : Radial n} (m : r.Mirror s)
    (e : Eligible (entries r.A) (entries r.N)) : Eligible (entries s.A) (entries s.N) := by
  change Eligible (first s.F s.i) (first s.F s.j)
  rw [m.flip,m.fi,m.fj,reflect_first,reflect_first,eligible_transpose]
  exact e

abbrev richSets (F : Square ℂ (Fin n)) :=
  Sum.elim (regularSets F) (Sum.elim (graphWalls F) (crossWalls F))

theorem rich_twins {κ : Type} [Finite κ]
    (P : Square ℂ (Fin 40) → V → Prop) (pP : ∀ F, Selectable (P F))
    (L : Square ℂ (Fin 40) → κ → Submodule ℂ V)
    (F : Square ℂ (Fin 40)) (h : Correct F) :
    ∃ r s : Radial 40, r.Twin s ∧ r.Rich ∧ s.Rich ∧ r.BroadColumns ∧
      P r.F r.y ∧ P s.F s.y ∧ Outside (L r.F) r.y ∧ Outside (L s.F) s.y := by
  have o (F : Square ℂ (Fin 40)) : Selectable (Ordinary F) :=
    choose_ranks (X := Mat4) (Y := V) (fun s => rowRange (freeInputs F s))
  obtain ⟨r,s,m,b,c,f,e,k,l,⟨x,q⟩,⟨y,t⟩⟩ :=
    twins_on (fun F v => Ordinary F v ∧ P F v) (fun F => (o F).and (pP F))
      (fun F => Sum.elim (richSets F) (L F)) F h (by decide)
  have left : r.RegularData := ⟨m.front,fun i => b (.inl (.inl (.inl i))),
    fun i => b (.inl (.inl (.inr i))),k⟩
  have right : s.RegularData := ⟨m.back,fun i => c (.inl (.inl (.inl i))),
    fun i => c (.inl (.inl (.inr i))),l⟩
  have a := active38 m left right
  exact ⟨r,s,m,⟨left,a.1,e,x,fun i => b (.inl (.inr (.inl i))),fun i => b (.inl (.inr (.inr i)))⟩,
    ⟨right,a.2,m.toMirror.eligible e,y,fun i => c (.inl (.inr (.inl i))),
      fun i => c (.inl (.inr (.inr i)))⟩,f,q,t,fun i => b (.inr i),fun i => c (.inr i)⟩

theorem Rich.three {r : Radial 40} (g : r.Rich) (e : finrank ℂ r.E = 3)
    (h : finrank ℂ r.H = 3) (j : finrank ℂ r.J ≤ 5) : finrank ℂ r.pairSpace ≤ 6 :=
  r.graph_three g.strong (by decide) (r.graph_if_equal (by omega)) h e j g.ordinary g.two g.groups

theorem Rich.four {r : Radial 40} (g : r.Rich) (e : finrank ℂ r.E = 4)
    (h : finrank ℂ r.H = 4) (j : finrank ℂ r.J ≤ 6) :
    ¬r.BroadColumns ∧ finrank ℂ r.pairSpace ≤ 6 := by
  have k := r.graph_four g.strong (by decide) g.two g.eligible g.smooth g.ordinary g.crosses h e j
  exact ⟨fun a => k (Or.inl a),le_of_not_gt fun a => k (Or.inr a)⟩

end Rank41.Radial

#print axioms Rank41.Radial.rich_twins
#print axioms Rank41.Radial.Rich.three
#print axioms Rank41.Radial.Rich.four
