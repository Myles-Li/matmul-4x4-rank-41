import MirrorLimit
import TernaryPencil
import InnerThirtyOne

/-! # The rank-two gap below sixteen simultaneous dimensions -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


theorem no_pair (o : r.Regular) (c : r.Covered) (h : n ≤ 40)
    (small : finrank ℂ r.simult ≤ 15) : ¬ r.HasPair := by
  intro p
  rcases r.regular_pair o c h p with l | ⟨_,_,q⟩
  · omega
  exact Three.no_thirty q

theorem pair_bound (z : ¬ r.HasPair) (pos : 0 < finrank ℂ r.E) :
    finrank ℂ r.pairSpace + 2 ≤ 2*finrank ℂ r.E := by
  have inj (a : perp r.y) (na : a ≠ 0) : Function.Injective (r.cut a) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w e
    by_contra nw
    exact z ⟨a,_,_,na,r.first_ne na nw e,r.cut_zero e⟩
  have i := LinearPencil.three_inputs r.cut r.cut_sub inj pos (perp_dim r.g.toFrame.right_ne)
  have j := r.dim_cokernel
  omega

theorem pair_bound15 (o : r.Regular) (c : r.Covered) (h : n ≤ 40)
    (small : finrank ℂ r.simult ≤ 15) (pos : 0 < finrank ℂ r.E) :
    finrank ℂ r.pairSpace + 2 ≤ 2*finrank ℂ r.E :=
  r.pair_bound (r.no_pair o c h small) pos

theorem reverse_small {s : Radial n} (m : r.Mirror s) (o : s.Regular) (h : n ≤ 40)
    (small : finrank ℂ s.simult ≤ 15) (low : finrank ℂ r.Q ≤ 4) :
    finrank ℂ r.G ≤ finrank ℂ r.Q := by
  by_contra! bad
  exact s.no_pair o m.back.cov h small (r.mirror_pair m bad low)

end Rank41.Radial

#print axioms Rank41.Radial.no_pair
#print axioms Rank41.Radial.pair_bound15
#print axioms Rank41.Radial.reverse_small
