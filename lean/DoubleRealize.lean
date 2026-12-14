import DoublePass

/-! # Joint realization of the two twelve-dimensional spaces -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Chart
variable (d : Chart t)

set_option maxHeartbeats 800000 in
theorem realize (i : X ≃ₗ[ℂ] third t) (j : X ≃ₗ[ℂ] d.thirdMatch) : Nonempty (Model d) := by
  obtain ⟨z,l,k,h⟩ := d.faithful
  have w : d.pairCode i j (j.symm z) = (0,0) := by
    rw [d.pairCode_at,j.apply_symm_apply]
    exact Prod.ext l k
  exact ⟨{
    A := change i d.move
    B := change j d.shift
    unitA := change_unit i d.move d.unit
    unitB := change_unit j d.shift d.shift_unit
    commA := change_comm i d.move d.commute
    commB := change_comm j d.shift d.shift_commute
    p := firstCode i
    sur := d.first_sur i
    sep := d.first_zero i
    swap := d.first_swap i
    left := rebase i j d.firstPart
    right := rebase i j d.lastPart
    passL := rebase_pass i j d.shift_first
    passR := rebase_pass i j d.shift_last
    matched := d.pair_sur i j
    z := j.symm z
    zeroL := congrArg Prod.fst w
    zeroR := congrArg Prod.snd w
    free := change_inj j d.shift h }⟩

theorem model : Nonempty (Model d) :=
  d.realize (coordinates12 d.contraction_ranks.1) (coordinates12 d.third_dim)

end Chart

theorem System.model (g : System t) (e : Eligible (entries r.A) (entries r.N)) :
    ∃ d : Chart t, Nonempty (Model d) := by
  obtain ⟨d⟩ := g.chart e
  exact ⟨d,d.model⟩

end Rank41.Ten

#print axioms Rank41.Ten.Chart.model
#print axioms Rank41.Ten.System.model
