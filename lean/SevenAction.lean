import SevenModule

/-! # Common eigenvectors of four commuting operators -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv


variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]

/-- The four multiplication operators, without a choice of eigenbasis. -/
structure Action (A : Type) [AddCommGroup A] [Module ℂ A] where
  op : Fin 4 → End ℂ A
  comm : ∀ i j x, op i (op j x) = op j (op i x)

namespace Action
variable (a : Action A) {S : Submodule ℂ A}

def Invariant (S : Submodule ℂ A) := ∀ i, ∀ x ∈ S, a.op i x ∈ S

def Eigen (z : V) (x : A) := ∀ i, a.op i x = z i • x

theorem restrict_eigen (s : a.Invariant S) (n : S ≠ ⊥) (I : Finset (Fin 4)) :
    ∃ x ∈ S, x ≠ 0 ∧ ∃ z : V, ∀ i ∈ I, a.op i x = z i • x := by
  induction I using Finset.induction_on generalizing S with
  | empty =>
    obtain ⟨x,m,u⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
    exact ⟨x,m,u,0,by simp⟩
  | @insert i I hi ih =>
    let L := (a.op i).restrict (s i)
    let : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr n
    obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue L
    obtain ⟨u,hu⟩ := hc.exists_hasEigenvector
    let D := S ⊓ LinearMap.ker (a.op i - c • LinearMap.id)
    have eq (x : A) : x ∈ D ↔ x ∈ S ∧ a.op i x = c • x := by
      simp only [D,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.sub_apply,
        LinearMap.smul_apply,LinearMap.id_apply,sub_eq_zero]
    have d : D ≠ ⊥ := by
      have m : u.val ∈ D := (eq _).mpr ⟨u.property,congrArg Subtype.val hu.apply_eq_smul⟩
      intro k
      rw [k,Submodule.mem_bot] at m
      exact hu.2 (Subtype.ext m)
    have w : a.Invariant D := by
      intro j v m
      obtain ⟨p,q⟩ := (eq _).mp m
      exact (eq _).mpr ⟨s _ _ p,by rw [a.comm,q,map_smul]⟩
    obtain ⟨x,h,l,z,p⟩ := ih w d
    refine ⟨x,h.1,l,Function.update z i c,?_⟩
    intro j m
    rcases Finset.mem_insert.mp m with rfl|m
    · rw [Function.update_self]; exact ((eq _).mp h).2
    rw [Function.update_of_ne (show j ≠ i from fun v => hi (v ▸ m))]
    exact p _ m

theorem eigen (s : a.Invariant S) (n : S ≠ ⊥) :
    ∃ (z : V) (x : A), x ∈ S ∧ x ≠ 0 ∧ a.Eigen z x := by
  obtain ⟨x,m,u,z,p⟩ := a.restrict_eigen s n Finset.univ
  exact ⟨z,x,m,u,fun i => p i (Finset.mem_univ i)⟩

end Action

end Rank41.Seven

#print axioms Rank41.Seven.Action.eigen
