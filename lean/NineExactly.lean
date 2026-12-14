import NineSpectrum

/-! # Exactly two independent words on the shared plane -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


theorem no_eight (o : s.Selected) (e : finrank ℂ s.simult = 14)
    (l : finrank ℂ s.E = 5) (h : finrank ℂ s.H = 4) (q : finrank ℂ s.pairSpace = 8)
    (g : finrank ℂ s.G = 5) : False := by
  have j := o.limits.da
  have b := s.dimW
  have p := s.imageJ.finrank_quotient_add_finrank
  rw [finrank_prod,dimV] at p
  change finrank ℂ s.G + _ = _ at p
  exact Eight.Data.impossible ⟨o,q,s.full_H h.ge,l,by omega,by omega,by omega⟩

structure Case (r s : Radial 40) (t : Twv.Frame r) : Prop where
  chart : r.FinalChart s
  four : finrank ℂ r.pairSpace = 4
  closed : t.Closed
  loss : finrank ℂ (LinearMap.ker t.res) = 3
  live : finrank ℂ t.live = 1
  single : finrank ℂ t.nullRows = 1
  display : ∃ f, t.Displays f 9

namespace Case
variable (d : Case r s t)
include d

theorem three : finrank ℂ (window t s) = 3 :=
  window_three t d.chart d.four d.loss d.live d.single d.closed

theorem exactly (p : Poles.initial s.F s.y) (h : Outside (Poles.walls s.F) s.y) :
    finrank ℂ (r.onPlane s.p) = 2 := by
  apply le_antisymm (common_le d.chart.toMirror t d.chart.no d.three)
  rcases alternative d.chart t d.loss p h with u|⟨a,b,c,e,g⟩
  · exact u
  exact (no_eight d.chart.other a b c e g).elim

end Case

end Rank41.Nine

#print axioms Rank41.Nine.no_eight
#print axioms Rank41.Nine.Case.exactly
