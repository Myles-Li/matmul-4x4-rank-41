import TrioAugment

/-! # An extra test imposes the corresponding first-label equation -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Five
variable (a : Five r s h k)
include a


theorem label_eq (i : Fin 5) (j : Fin 40) (b : V) (x : center r h k) :
    extraRead r.F (atLabel r (a.t i) j) b (form h k x.val) = 0 ↔
    r.F.left j (vecMulVec (value r h k (a.t i) x) b) = 0 := by
  let v := entries (r.F.left j) *ᵥ b
  change cut (radical (r.nodes (a.t i)))
    (vecMul v (project (orthMat (fixedPart r)) (form h k x.val))) = 0 ↔ _
  rw [project_fix (D := orthMat (fixedPart r)) (x := form h k x.val) x.property,
    cut_zero,form_eq,vecMul_sub,vecMul_vecMulVec,vecMul_vecMulVec,
    read_outer,value_eq,sub_dotProduct,smul_dotProduct]
  rw [dotProduct_comm v,dotProduct_comm v]
  let d := x.val.2 ⬝ᵥ v
  let c := x.val.1 ⬝ᵥ v
  change d • h - c • k ∈ radical (r.nodes (a.t i)) ↔ d - a.t i * c = 0
  constructor
  · intro p
    have m := p _ (a.single i)
    rw [outer_apply,dotProduct_sub,dotProduct_smul,dotProduct_smul,
      a.first_eval,a.last_eval,smul_eq_mul,smul_eq_mul,mul_one,mul_comm c] at m
    exact (smul_eq_zero.mp m).resolve_right (a.nz i)
  intro e C n
  rw [mulVec_sub,mulVec_smul,mulVec_smul,sub_eq_zero.mp e,
    ← r.test_eval a.front.cov (r.node_first n) a.joint,node_action n,
    smul_mulVec,smul_smul,mul_comm,sub_self]

theorem label_point (i : Fin 5) {j} (m : j ∈ r.cohort (a.t i)) :
    augmented r.F (atLabel r (a.t i) j) r.y (form h k a.point.val) = 0 := by
  refine Prod.ext ((a.reads r.y a.point).mpr a.killed)
    ((a.label_eq i j r.y a.point).mpr ?_)
  obtain ⟨n,e⟩ := r.cohort_mem.mp m
  change r.F.left j (vecMulVec (r.p - a.t i • r.x) r.y) = 0
  rw [sub_vecMulVec,smul_vecMulVec,map_sub,map_smul,smul_eq_mul,← e,ratio,
    div_mul_cancel₀ _ (r.active_nonzero j n),sub_self]

end Five

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Five.label_eq
#print axioms Rank41.Radial.Quint.Five.label_point
