import QuintHinge

/-! # A normalized row for each diagonal value -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv

namespace Independent
variable {h k : V} (a : Independent r s h k)
include a


theorem plane_dim (t : ℂ) :
    3 ≤ finrank ℂ (r.W ⊔ ray (k - t • h) : Submodule ℂ V) := by
  have l : r.W < r.W ⊔ ray (k-t • h) := lt_of_le_of_ne le_sup_left
    (fun e => a.right _ (e.ge (Submodule.mem_sup_right (in_ray _))))
  have j := Submodule.finrank_lt_finrank_of_lt l
  rw [a.counts.1] at j
  exact j

theorem line_at (t : ℂ) :
    ∃ v : V, v ⬝ᵥ h = 1 ∧ v ⬝ᵥ k = t ∧ ∀ C ∈ r.nodes t, C = vecMulVec (C *ᵥ h) v := by
  let D := r.W ⊔ ray (k - t • h)
  have n : h ∉ D := by
    intro m
    obtain ⟨z,j,b,w,e⟩ := Submodule.mem_sup.mp m
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp w
    have l : (1 + c * t) • h - c • k ∈ r.W := by
      rw [add_smul,one_smul,mul_smul,add_sub_assoc,← neg_sub,← smul_sub,← sub_eq_add_neg,
        ← eq_sub_of_add_eq e]
      exact j
    obtain ⟨b,q⟩ := a.apart l
    rw [b,zero_mul,add_zero] at q
    exact one_ne_zero q
  obtain ⟨v,b,j⟩ := separate_vec n
  let u := (h ⬝ᵥ v)⁻¹ • v
  have l : u ⬝ᵥ h = 1 := by
    rw [dotProduct_comm,dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ b]
  have g : D ≤ perp u := by
    intro z e
    change u ⬝ᵥ z = 0
    rw [dotProduct_comm,dotProduct_smul,j z e,smul_zero]
  have d := Submodule.eq_of_le_of_finrank_le g (by
    rw [perp_dim (show u ≠ 0 from fun p => one_ne_zero (l.symm.trans (by rw [p,zero_dotProduct])))]
    exact a.plane_dim _)
  have p : u ⬝ᵥ (k - t • h) = 0 := g (Submodule.mem_sup_right (in_ray _))
  rw [dotProduct_sub,dotProduct_smul,l,smul_eq_mul,mul_one,sub_eq_zero] at p
  refine ⟨u,l,p,fun C m => recover_outer l ?_⟩
  have f : D ≤ LinearMap.ker C.mulVecLin := by
    refine sup_le (fun _ w => (a.rows (r.node_first m) w).1)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
    change C *ᵥ (k - t • h) = 0
    rw [mulVec_sub,mulVec_smul,← r.test_eval a.front.cov (r.node_first m) a.joint,
      node_action m,smul_mulVec,sub_self]
  exact LinearMap.ext fun x => f (d.ge x.property)

theorem simple (t : ℂ) : finrank ℂ (r.nodes t) ≤ 1 := by
  obtain ⟨v,l,_,e⟩ := a.line_at t
  apply a.line_node (v := v) (fun z => one_ne_zero (l.symm.trans (by rw [z,zero_dotProduct])))
  exact fun C m => ⟨_,(e _ m).symm⟩

end Independent

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Independent.line_at
#print axioms Rank41.Radial.Quint.Independent.simple
