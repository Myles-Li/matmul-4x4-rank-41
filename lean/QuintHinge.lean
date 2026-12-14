import QuintAnchors

/-! # The center has two independent first variations -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv

namespace Independent
variable {h k : V} (a : Independent r s h k)
include a


def point (a : Independent r s h k) : center r h k := ⟨(r.x,r.p),a.member⟩

theorem killed : sample r h k r.y a.point = 0 :=
  Prod.ext (Prod.ext r.g.ax r.g.nx) (Prod.ext r.pure.ap r.pure.np)

theorem rank_bound : rk (sample r h k r.y) ≤ 2 := by
  have l : LinearMap.ker (sample r h k r.y) ≠ ⊥ := by
    intro m
    have p : a.point = 0 := m.le (LinearMap.mem_ker.mpr a.killed)
    exact r.g.toFrame.left_ne (congrArg Prod.fst (congrArg Subtype.val p))
  have ub := positive_sub l
  have cnt := (sample r h k r.y).finrank_range_add_finrank_ker
  have t := a.bound
  unfold rk
  omega

theorem spread : 2 ≤ rk ((sample r h k).flip a.point) := by
  have j : rk (tests r) ≤ rk ((sample r h k).flip a.point) :=
    rk_mono (fun _ p => congrArg Prod.fst p)
  apply le_trans _ j
  have d := (tests r).finrank_range_add_finrank_ker
  rw [test_size a.front,dimV] at d
  unfold rk
  omega

theorem hinge (b : Maximal r.F r.y) :
    rk (sample r h k r.y) = 2 ∧
    LinearMap.range ((sample r h k).flip a.point) = LinearMap.range (sample r h k r.y) ∧
    finrank ℂ (center r h k) = 3 ∧ finrank ℂ (fixedPart r) = 5 := by
  have d (z) : rk (sample r h k z) ≤ rk (sample r h k r.y) := by
    rw [a.same_rank,a.same_rank]
    exact b _ _
  have l : LinearMap.range ((sample r h k).flip a.point) ≤ LinearMap.range (sample r h k r.y) := by
    rintro _ ⟨z,rfl⟩
    refine Motion.vary_kernel _ (sample r h k z) ?_ a.killed
    exact Filter.Eventually.of_forall fun t => by rw [← map_smul,← map_sub];exact d _
  have e := le_antisymm a.rank_bound (a.spread.trans (Submodule.finrank_mono l))
  have p := Submodule.eq_of_le_of_finrank_le l (a.rank_bound.trans a.spread)
  have q : LinearMap.ker (sample r h k r.y) ≠ ⊥ := by
    intro m
    have v : a.point = 0 := m.le (LinearMap.mem_ker.mpr a.killed)
    exact r.g.toFrame.left_ne (congrArg Prod.fst (congrArg Subtype.val v))
  have t := positive_sub q
  have w := (sample r h k r.y).finrank_range_add_finrank_ker
  have j := a.size
  have u := a.bound
  refine ⟨e,p,?_⟩
  unfold rk at e
  omega

end Independent

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Independent.rank_bound
#print axioms Rank41.Radial.Quint.Independent.hinge
