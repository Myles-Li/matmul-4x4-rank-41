import QuintSaturate

/-! # Two exceptional evaluations force a fixed image plane -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


variable {h k : V}

def Fixed (r : Radial 40) (h k : V) := ∀ z,
  LinearMap.range (sample r h k z) ≤ LinearMap.range (sample r h k r.y)

namespace Five
variable (a : Five r s h k)
include a

theorem limit (z : V) : rk (sample r h k z) ≤ 2 := by
  apply le_trans _ a.rank_bound
  rw [a.same_rank,a.same_rank]
  exact a.maximal _ _

theorem movement (p : ¬ Fixed r h k) :
    ∃ q, Pivot.Data (sample r h k) r.y a.point q := by
  unfold Fixed at p
  push Not at p
  obtain ⟨z,n⟩ := p
  obtain ⟨_,⟨x,rfl⟩,m⟩ := Set.not_subset.mp n
  obtain ⟨q,u,t⟩ := Submodule.exists_le_ker_of_notMem m
  obtain ⟨d,e,_⟩ := a.hinge a.maximal
  exact ⟨q,a.limit,d,e,a.killed,fun w => t (show sample r h k r.y w ∈
    LinearMap.range (sample r h k r.y) from ⟨_,rfl⟩),z,fun g => u (LinearMap.congr_fun g x)⟩

theorem regular {t : ℂ} {z : V} (n : z ≠ 0) (m : (z,t • z) ∈ center r h k) :
    sample r h k r.y ⟨_,m⟩ ≠ 0 := by
  let F := sample r h k r.y
  have d := F.finrank_range_add_finrank_ker
  rw [a.dimension,show finrank ℂ (LinearMap.range F) = 2 from (a.hinge a.maximal).1] at d
  have b : a.point ≠ 0 := fun u => r.g.toFrame.left_ne (congrArg Prod.fst (congrArg Subtype.val u))
  have l : Submodule.span ℂ {a.point} ≤ LinearMap.ker F :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr a.killed
  have e := Submodule.eq_of_le_of_finrank_le l (by rw [finrank_span_singleton b];omega)
  intro p
  obtain ⟨c,j⟩ := Submodule.mem_span_singleton.mp
    (e.ge (show (⟨_,m⟩ : center r h k) ∈ LinearMap.ker F from p))
  have w : c • r.x = z := congrArg Prod.fst (congrArg Subtype.val j)
  have v : c • r.p = t • z := congrArg Prod.snd (congrArg Subtype.val j)
  have u := congrArg r.q v
  rw [← w,map_smul,map_smul,map_smul,r.pure.qx,smul_zero,smul_zero,smul_eq_mul] at u
  exact n (by rw [← w,(mul_eq_zero.mp u).resolve_right r.pure.qp,zero_smul])

omit a in
theorem graph {t : ℂ} {z : V} (m : (z,t • z) ∈ center r h k) {w : Values}
    (j : w ∈ LinearMap.range ((sample r h k).flip ⟨_,m⟩)) : w.2 = t • w.1 := by
  obtain ⟨u,rfl⟩ := j
  change (r.A (vecMulVec (t • z) u),r.N (vecMulVec (t • z) u)) =
    t • (r.A (vecMulVec z u),r.N (vecMulVec z u))
  rw [smul_vecMulVec,map_smul,map_smul,Prod.smul_mk]

end Five

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Five.movement
#print axioms Rank41.Radial.Quint.Five.regular
#print axioms Rank41.Radial.Quint.Five.graph
