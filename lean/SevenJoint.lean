import SevenSuccessor

/-! # Normalized eigenvalues and invariant subspaces -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

def action : Action X where
  op i := m.T (axis i)
  comm _ _ x := m.comm _ _ x

theorem expand_T (x : X) (a : V) :
    m.T a x = ∑ i : Fin 4, a i • m.action.op i x := by
  conv_lhs => rw [← coord_sum a,map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,LinearMap.smul_apply];rfl

theorem invariant {S : Submodule ℂ X} (h : m.action.Invariant S) (a : V)
    {x : X} (p : x ∈ S) : m.T a x ∈ S := by
  rw [m.expand_T]
  exact S.sum_mem (fun i _ => S.smul_mem _ (h _ _ p))

theorem mod_action {S : Submodule ℂ X} {x : X} {z : V}
    (h : ∀ i, m.action.op i x - z i • x ∈ S) (a : V) :
    m.T a x - (a ⬝ᵥ z) • x ∈ S := by
  rw [m.expand_T,dotProduct,Finset.sum_smul,← Finset.sum_sub_distrib]
  apply S.sum_mem
  intro i _
  rw [← smul_smul,← smul_sub]
  exact S.smul_mem _ (h _)

theorem normalized {S : Submodule ℂ X} {x : X} {z : V} (n : x ∉ S)
    (h : ∀ i, m.action.op i x - z i • x ∈ S) : y ⬝ᵥ z = 1 := by
  have v := m.mod_action h y
  rw [m.unit] at v
  have p : (1 - y ⬝ᵥ z) • x ∈ S := by rw [sub_smul,one_smul]; exact v
  by_contra e
  exact n ((S.smul_mem_iff (sub_ne_zero.mpr (Ne.symm e))).mp p)

theorem eigen_at {x : X} {z : V} (h : m.action.Eigen z x) (a : V) :
    m.T a x = (a ⬝ᵥ z) • x := by
  rw [m.expand_T,dotProduct,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [h i,smul_smul]

theorem visible {x : X} {z : V} (h : m.action.Eigen z x) (e : m.trace x = 0) : x = 0 := by
  apply m.trace_separates
  intro a b c
  simp only [m.eigen_at h,map_smul,e,smul_zero]

end Model

end Rank41.Seven

#print axioms Rank41.Seven.Model.normalized
#print axioms Rank41.Seven.Model.visible
