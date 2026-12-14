import QuintEigen

/-! # The two anchor evaluations have distinct eigenvalues -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


variable {h k : V} {t : ℂ} {l : Duo →ₗ[ℂ] ℂ} {L : End ℂ Duo}

theorem another_eigen (e : Eigen L l t) {w : Duo} (n : l w ≠ 0) (p : L w = t • w)
    (m : ¬ ∀ x, L x = t • x) : ∃ b q, Eigen L q b ∧ b ≠ t := by
  push Not at m
  obtain ⟨z,v⟩ := m
  let W := Submodule.span ℂ {w}
  have nw : w ≠ 0 := fun u => n (by rw [u,map_zero])
  have o : L z - t • z ∉ W := by
    intro a
    obtain ⟨c,k⟩ := Submodule.mem_span_singleton.mp a
    have j := congrArg l k
    rw [map_smul,map_sub,map_smul,e.2,smul_eq_mul,smul_eq_mul,sub_self] at j
    rw [(mul_eq_zero.mp j).resolve_right n,zero_smul] at k
    exact v (sub_eq_zero.mp k.symm)
  obtain ⟨q,j,a⟩ := Submodule.exists_le_ker_of_notMem o
  have nq : q ≠ 0 := fun u => j (by rw [u];rfl)
  have b := q.finrank_range_add_finrank_ker
  rw [finrank_prod,finrank_self] at b
  have nn := positive_sub (mt LinearMap.range_eq_bot.mp nq)
  have k := Submodule.eq_of_le_of_finrank_le a (by
    rw [show finrank ℂ W = 1 from finrank_span_singleton nw]
    omega)
  obtain ⟨c,u⟩ := Pivot.proportional (l := q) (m := q.comp L) (by
    intro x j
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp (k.ge (LinearMap.mem_ker.mpr j))
    have y : q w = 0 := a (Submodule.subset_span (Set.mem_singleton _))
    rw [LinearMap.comp_apply,map_smul,p,map_smul,map_smul,y,smul_zero,smul_zero])
  refine ⟨c,q,⟨nq,u⟩,fun y => j ?_⟩
  rw [map_sub,map_smul,show q (L z) = c * q z from u z,y,smul_eq_mul,sub_self]

namespace Five
variable (a : Five r s h k)
include a

theorem split_eigen (d : Acts r h k L) (e : Eigen L l t) : ∃ b q, Eigen L q b ∧ b ≠ t := by
  obtain ⟨_,⟨z,n,j⟩,eq⟩ := a.rank_two d e
  obtain ⟨i,m⟩ := a.active n
  have p : (pencil r l).transpose *ᵥ z ≠ 0 := by
    intro u
    obtain ⟨x,v⟩ := eq.ge (show z ∈ LinearMap.ker (pencil r l).transpose.mulVecLin from u)
    apply m
    rw [← v,a.at_value,a.at_index j m,sub_self,zero_mul]
  obtain ⟨w,u⟩ : ∃ w : V, l (responses r z w) ≠ 0 := by
    by_contra! h
    exact p (dot_tests fun w => by rw [dotProduct_comm,pencil_eq,h])
  apply another_eigen e u _ (a.not_scalar d t)
  rw [show L (responses r z w) = responses r (t • z) w from d ⟨_,j⟩ w]
  unfold responses
  rw [smul_vecMulVec,map_smul,map_smul,Prod.smul_mk]

theorem eigenvalues (d : Acts r h k L) : ∃ t l b q, Eigen L l t ∧ Eigen L q b ∧ b ≠ t := by
  obtain ⟨t,e⟩ := Module.End.exists_eigenvalue L.dualMap
  obtain ⟨l,n⟩ := e.exists_hasEigenvector
  have b : Eigen L l t := ⟨n.2,fun w => LinearMap.congr_fun n.apply_eq_smul w⟩
  obtain ⟨c,q,f,j⟩ := a.split_eigen d b
  exact ⟨t,l,c,q,b,f,j⟩

end Five

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.another_eigen
#print axioms Rank41.Radial.Quint.Five.eigenvalues
