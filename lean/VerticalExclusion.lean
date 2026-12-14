import VerticalSingle
import ColOutput

/-! # Exclusion of a vertical fiber when no member drops rank -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


open Rank41.Column

namespace Vertical.Witness
variable {v : Vertical d} (w : v.Witness)

theorem outputs (p : d.Intact) (g : r.BroadColumns) {a b : V} (n : w.component b a ≠ 0) :
    ∀ i ∈ v.flat \ r.I, r.F.output i ∈ rowLine (w.q a) := by
  have h : native r v.flat ≤ (rowLine (w.q a)).comap (out r.F) := by
    apply w.fill p g
    intro x
    rw [Submodule.mem_comap,w.identity,two_nsmul]
    obtain ⟨c,k⟩ := Submodule.mem_span_singleton.mp (w.line p g n x)
    rw [← k,vecMulVec_smul]
    exact (rowLine _).add_mem ((rowLine _).smul_mem c (rowLine_mem _ _))
      ((rowLine _).smul_mem c (rowLine_mem _ _))
  intro i f
  have x : Pi.single i 1 ∈ native r v.flat := by
    apply (Rank41.off_iff _ _).mpr
    intro j l
    apply Pi.single_eq_of_ne
    rintro rfl
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp f
    exact (Finset.mem_union.mp l).elim (fun z => Finset.mem_compl.mp z a) b
  have l := Submodule.mem_comap.mp (h x)
  simpa [out,Pi.single_apply] using l

include w in
theorem impossible (p : d.Intact) (g : r.BroadColumns) : False := by
  obtain ⟨b,a,n⟩ := w.component_ne
  have k : w.q a ≠ 0 := by
    intro z
    apply n
    rw [component,LinearMap.comp_apply,z,map_zero]
  have cut : Column.Cut r.F v.input (v.flat \ r.I) v.z := by
    refine ⟨r.correct,v.nz,by rw [v.input_dim];decide,fun _ m => m.2,?_⟩
    exact fun M m i f => (v.flat_iff _).mp (Finset.mem_sdiff.mp f).1 M m
  have size : 6 ≤ (v.flat \ r.I).card := by
    have y := native_dim v.anchors d.two
    rw [w.six p g] at y
    rw [Finset.card_sdiff_of_subset v.anchors,← y,d.two]
  have q := (cut.six k (w.outputs p g n) size).2
  apply k
  apply v.detect_row p
  intro i f
  rw [← Column.turn_left]
  exact q i (fun m => f (Finset.mem_sdiff.mp m).1)

end Vertical.Witness

theorem Chart.Intact.impossible (p : d.Intact) (g : r.BroadColumns) : False := by
  obtain ⟨v⟩ := p.vertical.normalized
  obtain ⟨w⟩ := v.witness p
  exact w.impossible p g

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Intact.impossible
