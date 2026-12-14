import TrioHidden

/-! # At least two independent second readings on the outside labels -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Trio
variable (a : Trio r s h k)


theorem one_scalar {l : V} (i : Fin 5) (M : firstSlot r) (x : a.hidden l × a.hidden l) :
    oneSide r (a.basisTest i) M ⬝ᵥ a.jointReads l x =
      oneSide r (a.basisTest i) M ⬝ᵥ
        rightData r (vecMulVec l (x.1.val - a.t i • x.2.val)) := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j ∈ footprint r (a.basisTest i)
  · obtain ⟨n,t⟩ := r.cohort_mem.mp (within (a.single i) e)
    congr 1
    rw [a.joint_eq,Pi.sub_apply,scale_apply,record_on _ n,record_on _ n]
    change _ = r.F.right j (vecMulVec l (x.1.val - a.t i • x.2.val))
    rw [vecMulVec_sub,vecMulVec_smul,map_sub,map_smul,smul_eq_mul,← t,ratio]
  rw [oneSide_loc a.front.cov _ _ ⟨M,rfl⟩ j e,zero_mul,zero_mul]

theorem outside_rank (p : Augmented r.F r.y) (o : Outside (tripleWalls r.F) r.y)
    {l : V} (n : l ≠ 0) : 2 ≤ rk (a.outsideReads l) := by
  have b : 18 + projection a.activeSet (a.jointReads l) ≤
      a.activeSet.card + finrank ℂ a.remaining + 3 * 1 := by
    apply a.combine
    intro i _
    let W : a.hidden l × a.hidden l →ₗ[ℂ] V := (a.hidden l).subtype.comp
      ((LinearMap.fst ℂ _ _) - a.t i • (LinearMap.snd ℂ _ _))
    let T := (dotLeft (a.v i)).comp W
    have j := (LinearMap.range T).finrank_le
    rw [finrank_self] at j
    have u := T.finrank_range_add_finrank_ker
    refine ⟨LinearMap.ker T,by omega,?_⟩
    intro M x m
    have y : a.v i ⬝ᵥ (x.1.val - a.t i • x.2.val) = 0 := m
    rw [a.one_scalar,Five.basisTest,oneSide_dot a.front.cov (r.node_first (a.single i)),
      pairing_swap,pairing_outer,← mulVec_mulVec,outer_apply,dotProduct_comm _ (a.v i),y,
      zero_smul,mulVec_zero,dotProduct_zero]
  rw [a.joint_rank o n] at b
  obtain ⟨d,_,u⟩ := a.only p
  rw [d] at b
  have w := a.other_card
  have g : rk (a.outsideReads l) + finrank ℂ (a.hidden l) = 4 :=
    (a.outsideReads l).finrank_range_add_finrank_ker.trans dimV
  omega

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Trio.one_scalar
#print axioms Rank41.Radial.Quint.Trio.outside_rank
