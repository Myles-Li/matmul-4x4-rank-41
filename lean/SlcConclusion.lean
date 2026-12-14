import SlcRecover
import SelectedChart

/-! # A nonsingular slice for square systems with at most four rows -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Radial

theorem bijective (r : Radial 40) (o : r.Selected) (a : Generic r.F r.y)
    (np : ¬ r.HasPair) (sm : finrank ℂ r.simult = 12)
    (d : finrank ℂ r.pairSpace = finrank ℂ r.E)
    (k : finrank ℂ r.pairSpace ≤ 4)
    (all : (⨆ b, LinearMap.range (r.slice b)) = ⊤) :
    ∃ b : V, Function.Bijective (r.slice b) := by
  by_contra! no
  obtain ⟨D,f,g⟩ := singular_family r o.strong.cov np sm d k all no
  obtain ⟨w⟩ := extend r o.two o.strong.cov sm a f g
  obtain ⟨p⟩ := choose_point r o.eligible
  obtain ⟨s⟩ := section_exists w p
  obtain ⟨u,v,yu,yv,bu,bv,cu,cv⟩ := s.duals
  let z : Axes s := ⟨u,v,yu,yv,bu,bv,cu,cv⟩
  exact (by decide : ¬ 42 ≤ 40) (z.bound o.strong.cov o.two np)

end Rank41.Slc

#print axioms Rank41.Slc.bijective
