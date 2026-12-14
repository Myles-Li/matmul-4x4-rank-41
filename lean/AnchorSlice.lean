import MovingPanel
import InnerDuality
import EligiblePencil
import FourSliceBound

/-! # After imposing both anchor equations a chosen row is still arbitrary -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


theorem eligible_slice (p : Eligible (entries r.A) (entries r.N)) {z : V} (nz : z ≠ 0) :
    Function.Surjective ((atRow z).comp r.adjust) := by
  let L := (atRow z).comp r.adjust
  by_contra notonto
  have low : finrank ℂ (LinearMap.range L) < 4 := by
    by_contra! b
    exact notonto (LinearMap.range_eq_top.mp (Submodule.eq_of_le_of_finrank_le le_top
      (by rw [finrank_top,dimV]; exact b)))
  have d := ann_dim (LinearMap.range L)
  obtain ⟨w,m,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show ann (LinearMap.range L) ≠ ⊥ from fun e => by rw [e,finrank_bot,add_zero] at d; exact (ne_of_lt low) d)
  let B := vecMulVec z w
  let a := pairing B (vecMulVec r.d r.y)
  let b := pairing B (vecMulVec r.e r.y)
  have e : pairing B = a • r.A + b • r.N := by
    apply LinearMap.ext
    intro M
    have t : pairing B (r.adjust M) = 0 := by
      rw [pairing_swap,pairing_outer,dotProduct_mulVec,dotProduct_comm]
      exact ann_iff.mp m _ ⟨M,rfl⟩
    rw [adjust_eq,map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at t
    change pairing B M = a * r.A M + b * r.N M
    unfold a b
    linear_combination t
  have eq : B = a • entries r.A + b • entries r.N := by
    rw [← entries_pairing B,e,map_add,map_smul,map_smul]
  by_cases t : b = 0
  · rw [t,zero_smul,add_zero] at eq
    have u : a ≠ 0 := fun e => vecMulVec_ne_zero nz nw (eq.trans (by rw [e,zero_smul]))
    have j := p.first
    have h : entries r.A = vecMulVec (a⁻¹ • z) w := by
      rw [smul_vecMulVec,show vecMulVec z w = _ from eq,inv_smul_smul₀ u]
    rw [h] at j
    exact absurd (j.trans (Matrix.rank_vecMulVec_le _ _)) (by decide)
  have k := p.diff (-(b⁻¹ * a))
  have q : entries r.N - -(b⁻¹ * a) • entries r.A = vecMulVec (b⁻¹ • z) w := by
    rw [smul_vecMulVec,show vecMulVec z w = _ from eq,smul_add,inv_smul_smul₀ t,
      neg_smul,sub_neg_eq_add,smul_smul,add_comm]
  rw [q] at k
  exact absurd (k.trans (Matrix.rank_vecMulVec_le _ _)) (by decide)

theorem detect_column (g : r.Covered) (z : V) {v : V}
    (kill : ∀ M, Respects r.F r.X M → vecMul z M = 0 → M *ᵥ v = 0) : v = 0 := by
  by_contra nv
  obtain ⟨w,hw⟩ := normalized_dot nv
  obtain ⟨a,x,y,k,na⟩ := common_zero_three (evalCol r.A w) (evalCol r.N w) (dotLeft z)
  have e := kill (vecMulVec a w) (g _ x y)
    (by rw [vecMul_vecMulVec,show z ⬝ᵥ a = 0 from k,zero_smul])
  rw [outer_apply,dotProduct_comm w v,hw,one_smul] at e
  exact na e

theorem onto_column {v : V} (nv : v ≠ 0) : Function.Surjective (atCol v) := by
  obtain ⟨w,hw⟩ := normalized_dot nv
  exact fun u => ⟨vecMulVec u w,by rw [atCol_apply,outer_apply,dotProduct_comm w v,hw,one_smul]⟩

end Rank41.Radial

#print axioms Rank41.Radial.eligible_slice
#print axioms Rank41.Radial.detect_column
