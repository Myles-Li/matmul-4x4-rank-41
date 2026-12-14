import NineGap

/-! # Common words from the two radial constraints -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


theorem common (m : r.Mirror s) (t : Twv.Frame r)
    (k : finrank ℂ (LinearMap.ker t.res) = 3) :
    3 * finrank ℂ s.G + 3 ≤ 3 * finrank ℂ s.Q + 2 * finrank ℂ (r.onPlane s.p) := by
  have h := reflected_gap m t k
  have p := s.twin_size (q := r.p) m.back m.reverse.scores
  have e := (s.watchMove r.p).finrank_range_add_finrank_ker
  have z := s.shared_rank r.p
  have w := Submodule.finrank_mono m.reverse.joint
  rw [jointPlane_dim] at w
  unfold rk at z
  omega

theorem common_two (m : r.Mirror s) (t : Twv.Frame r)
    (k : finrank ℂ (LinearMap.ker t.res) = 3) (j : finrank ℂ s.Q ≤ finrank ℂ s.G) :
    2 ≤ finrank ℂ (r.onPlane s.p) := by
  have a := common m t k
  omega

set_option maxHeartbeats 800000 in
theorem budget {b : Prop} {e h f j c g d a : ℕ}
    (l : Limits b e h f j c g d a) (lo : 5 ≤ f) (n : a ≤ 15)
    (p : a = 12 → f ≤ e) : c ≤ g ∨
      (a = 14 ∧ e = 5 ∧ h = 4 ∧ f = 8 ∧ g = 5) := by
  obtain ⟨dh,dj,da,dc,de,pv,pin,dg,half,tight,sat,_,_,_,_,_,few,small⟩ := l
  clear half tight
  have z := few n (by omega)
  clear pin sat lo few
  by_cases x : a = 12
  · exact Or.inl (by have := p x;omega)
  by_cases y : a = 13
  · exact Or.inl (by have := small (by omega);omega)
  by_cases t : c ≤ g
  · exact Or.inl t
  have u : 5 ≤ e := by omega
  have v : e ≤ 5 := by omega
  right
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem alternative (a : r.FinalChart s) (t : Twv.Frame r)
    (k : finrank ℂ (LinearMap.ker t.res) = 3)
    (p : Poles.initial s.F s.y) (h : Outside (Poles.walls s.F) s.y) :
    2 ≤ finrank ℂ (r.onPlane s.p) ∨
      (finrank ℂ s.simult = 14 ∧ finrank ℂ s.E = 5 ∧ finrank ℂ s.H = 4 ∧
        finrank ℂ s.pairSpace = 8 ∧ finrank ℂ s.G = 5) := by
  have no := s.no_pair a.other.reg a.back.cov (by decide) a.opp
  exact (budget a.other.limits (five a.toMirror t k) a.opp
    (fun e => Poles.pair_le a.other no e p h)).imp_left (common_two a.toMirror t k)

end Rank41.Nine

#print axioms Rank41.Nine.common
#print axioms Rank41.Nine.common_two
#print axioms Rank41.Nine.budget
#print axioms Rank41.Nine.alternative
