import QuintTwo

/-! # The rank gained when every active position is seen -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


def SeesAll (r : Radial 40) (C : Mat4) := ∀ i ∉ r.I, weight r C i ≠ 0

theorem rank_count (r : Radial 40) (C : Mat4) :
    finrank ℂ (LinearMap.range (weighted r C)) + finrank ℂ (LinearMap.ker (weighted r C)) = 28 :=
  (weighted r C).finrank_range_add_finrank_ker.trans (by
    rw [finrank_prod,first_dim])

namespace Case
variable (a : Case r s)
include a

theorem lower {C : Mat4} (t : Total r C) (d : 7 ≤ finrank ℂ (envelope r)) :
    26 ≤ finrank ℂ (LinearMap.range (weighted r C)) := by
  have k := a.kernel t d (LinearMap.ker (tests r)) (by
    intro x _ z h _
    have m := first_iff.mp x.1.property
    rw [h] at m
    exact Prod.ext m.1 m.2)
  rw [test_size a.front] at k
  have z := rank_count r C
  omega

theorem higher {C : Mat4} (t : Total r C) (d : 7 ≤ finrank ℂ (envelope r))
    (f : SeesAll r C) : 27 ≤ finrank ℂ (LinearMap.range (weighted r C)) := by
  have k := a.kernel t d (ray r.y) (by
    intro x e z h j
    have g : shift r x = 0 := by
      funext i
      by_cases m : i ∈ r.I
      · exact (Rank41.off_iff _ _).mp (shifted_off a.front.cov x) i m
      have y : weight r C i * shift r x i = 0 := congrFun e i
      exact (mul_eq_zero.mp y).resolve_left (f i m)
    apply a.axis
    intro B
    rw [← j,← h,pair_weight a.front.cov g])
  have u := k.trans (dim_ray _)
  have z := rank_count r C
  omega

end Case

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.lower
#print axioms Rank41.Radial.Quint.Case.higher
