import HorizontalCeilingLoss

/-! # Exclusion of the ten-dimensional system -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


open Horizontal

theorem Drop.impossible {u : V} (g : Drop d u) : False := by
  obtain ⟨m⟩ := d.model
  obtain ⟨v,n,p⟩ := Chart.direction_normal g.jump
  let W := sectionAt (Drop.residualSpace m) (perp v)
  obtain ⟨b,k,f⟩ := choose_more d n W
  obtain ⟨Z,z,o,q⟩ := Chart.scalars g.jump b
  have h := Chart.on_direction p z
  apply k.loss n inf_le_right ((Submodule.finrank_mono inf_le_left).trans (g.upper m))
    f (here_iff.mpr ⟨z.1,h,q⟩) o
  intro M j l
  refine ⟨Drop.contains m z M j l,fun x => ?_⟩
  change v ⬝ᵥ (blocks r.F M Z *ᵥ x) = 0
  rw [dotProduct_mulVec,blocks_row,h,← readAt_eq,map_zero,zero_dotProduct]

theorem System.impossible (a : System t) (e : Eligible (entries r.A) (entries r.N))
    (g : r.BroadColumns) : False := by
  obtain ⟨d⟩ := a.chart e
  obtain ⟨c,h⟩ := Chart.jumps (d := d) fun p => p.impossible g
  obtain ⟨_,l⟩ := h.select
  exact l.impossible

theorem only_nine {s : Radial 40} (a : r.FinalChart s) (m : finrank ℂ r.pairSpace = 4)
    (h : t.Closed) (u : t.Unstable) :
    finrank ℂ (LinearMap.ker t.res) = 3 ∧ finrank ℂ t.live = 1 ∧
      finrank ℂ t.nullRows = 1 ∧ ∃ f, t.Displays f 9 := by
  rcases t.nine_or_ten a u with j|⟨k,l,n,y⟩
  · exact j
  exact (System.impossible ⟨m,a.no,a.chosen.two,h,a.slots.2.2,k,l,n,y⟩
    a.chosen.eligible a.broad).elim

end Rank41.Ten

#print axioms Rank41.Ten.Drop.impossible
#print axioms Rank41.Ten.System.impossible
#print axioms Rank41.Ten.only_nine
