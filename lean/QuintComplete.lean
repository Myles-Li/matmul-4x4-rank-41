import QuintSpecial

/-! # Every distinguished coordinate is seen by a total test -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv

namespace Parallel
variable {μ : ℂ} {v : V} (a : Parallel r s μ v)
include a


theorem complete {C : Mat4} (t : Total r C) {i : Fin 40} (m : i ∈ r.cohort μ) :
    weight r C i ≠ 0 := by
  intro z
  let I := (r.cohort μ).erase i
  let f := (coordinateMap I).comp (rightData r)
  have h : LinearMap.ker f ≤ Block r := by
    intro B b
    apply a.captures
    intro M j
    apply (orthMat_iff _ _).mpr
    intro X e
    rw [adjoint,← recover _ r.correct,r.pair_out]
    apply Finset.sum_eq_zero
    intro k _
    rw [send_apply]
    by_cases q : k ∈ r.groupAt μ
    · by_cases n : k ∈ r.I
      · rw [Pencil2.label_off a.front.cov e n,zero_mul,zero_mul]
      by_cases u : k = i
      · subst k
        rw [show pairing (r.F.output i) M = 0 from t _ n z _ (r.node_first j),mul_zero]
      have l : k ∈ I := Finset.mem_erase.mpr ⟨u,Finset.mem_sdiff.mpr ⟨q,n⟩⟩
      rw [show r.F.right k B = 0 from congrFun (LinearMap.mem_ker.mp b) ⟨k,l⟩,
        mul_zero,zero_mul]
    rw [j k q,mul_zero]
  have k := Submodule.finrank_mono h
  rw [block_size,a.counts.1] at k
  have p := f.finrank_range_add_finrank_ker
  rw [dimM] at p
  have l := (LinearMap.range f).finrank_le
  rw [finrank_pi,Fintype.card_coe,show I.card = 7 by unfold I;rw [Finset.card_erase_of_mem m,a.eight.1]] at l
  omega

end Parallel

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Parallel.complete
