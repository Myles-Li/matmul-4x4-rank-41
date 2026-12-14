import QuintBand

/-! # Four independent relations at the distinguished group -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv

namespace Parallel
variable {μ : ℂ} {v : V} (a : Parallel r s μ v)
include a


theorem block_le : Block r ≤ Wide v := by
  intro B m
  apply LinearMap.mem_ker.mpr
  apply dot_tests
  intro z
  rw [atCol_apply,dotProduct_mulVec,dotProduct_comm]
  exact a.hyper.le (a.sub (m z))

theorem saving :
    ∃ D ≤ orth r (LinearMap.range (blend r v)),
      Located D (r.cohort μ) ∧ 4 ≤ finrank ℂ D := by
  let I := r.cohort μ
  let g := (coordinateMap I).comp (rightData r)
  have p : rk (g.domRestrict (Wide v)) ≤ 4 := by
    have l : Block r ≤ Wide v ⊓ LinearMap.ker g := by
      intro B m
      exact ⟨a.block_le m,LinearMap.mem_ker.mpr (funext fun i => a.eight.2 _ m _ i.property)⟩
    have h := Submodule.finrank_mono l
    rw [block_size,a.counts.1] at h
    have d := Twv.balance (Wide v) g
    rw [← LinearMap.range_domRestrict,wide_dim a.nv] at d
    unfold rk
    omega
  have b : rk ((coordinateMap I).comp (blend r v)) ≤ 4 := by
    apply le_trans _ p
    apply Submodule.finrank_mono
    rintro _ ⟨x,rfl⟩
    refine ⟨μ • x.1 - x.2,?_⟩
    funext i
    obtain ⟨n,u⟩ := r.cohort_mem.mp i.property
    change r.F.right i.val (μ • x.1.val - x.2.val) = blend r v x i.val
    rw [blend_eq,map_sub,map_smul,smul_eq_mul,u,div_self (r.active_nonzero _ n),one_mul]
  obtain ⟨D,l,m,d⟩ := patch (blend r v) (I := I) (fun _ h => (r.cohort_mem.mp h).1)
  have e : I.card = 8 := a.eight.1
  exact ⟨D,l,m,by omega⟩

theorem ordinary {u : V} (nu : u ≠ 0) {c : ℂ} (m : vecMulVec u v ∈ r.nodes c) :
    ∃ D ≤ orth r (LinearMap.range (blend r v)), Located D (r.cohort c) ∧ 4 ≤ finrank ℂ D := by
  let C := vecMulVec u v
  refine ⟨LinearMap.range (oneSide r C),?_,
    (oneSide_loc a.front.cov C).widen (within m),a.four nu a.nv m⟩
  rintro _ ⟨M,rfl⟩
  apply orth_iff.mpr
  refine ⟨(Rank41.off_iff _ _).mpr (fun i h => oneSide_loc a.front.cov C _
    ⟨M,rfl⟩ i (fun e => (belongs.mp e).1 h)),?_⟩
  rintro _ ⟨x,rfl⟩
  have zero (B : Wide v) : pairing C (M.val * B.val) = 0 := by
    unfold C
    rw [pairing_swap,pairing_outer,← mulVec_mulVec,show B.val *ᵥ v = 0 from B.property,
      mulVec_zero,dotProduct_zero]
  have f := r.node_first m
  change weighted r C (0,M) ⬝ᵥ (r.scale r.P (rightData r x.1.val) -
    r.scale r.X (rightData r x.2.val)) = 0
  rw [dotProduct_sub,(orthogonal a.front.cov f _ _).1,(orthogonal a.front.cov f _ _).2]
  change oneSide r (r.nextTest C) M ⬝ᵥ rightData r x.1.val -
    oneSide r C M ⬝ᵥ rightData r x.2.val = 0
  rw [node_action m,oneSide_dot a.front.cov (r.firstPanel.smul_mem _ f),
    oneSide_dot a.front.cov f,pairing_swap,map_smul,pairing_swap _ (vecMulVec u v),
    zero x.1,zero x.2,smul_zero,sub_zero]

end Parallel

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Parallel.saving
#print axioms Rank41.Radial.Quint.Parallel.ordinary
