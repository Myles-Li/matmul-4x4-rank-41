import SevenAction

/-! # Extending an invariant subspace by one dimension -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv


variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]

namespace Action
variable (a : Action A) {S : Submodule ℂ A}

def quotient (h : a.Invariant S) : Action (A ⧸ S) where
  op i := S.mapQ S (a.op i) (h i)
  comm i j x := by
    obtain ⟨u,rfl⟩ := S.mkQ_surjective x
    exact congrArg S.mkQ (a.comm i j u)

theorem modulo (h : a.Invariant S) (n : S ≠ ⊤) :
    ∃ (z : V) (x : A), x ∉ S ∧ ∀ i, a.op i x - z i • x ∈ S := by
  have k : (⊤ : Submodule ℂ (A ⧸ S)) ≠ ⊥ := by
    intro e
    apply n
    apply top_unique
    intro x _
    apply (Submodule.Quotient.mk_eq_zero _).mp
    exact (show S.mkQ x ∈ (⊥ : Submodule ℂ (A ⧸ S)) by rw [← e];trivial)
  obtain ⟨z,v,_,m,d⟩ := (a.quotient h).eigen (S := ⊤) (fun _ _ _ => Submodule.mem_top) k
  obtain ⟨x,rfl⟩ := S.mkQ_surjective v
  refine ⟨z,x,fun v => m ((Submodule.Quotient.mk_eq_zero _).mpr v),fun i => ?_⟩
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change S.mkQ (_ - _) = 0
  rw [map_sub,map_smul]
  exact sub_eq_zero.mpr (d i)

omit [FiniteDimensional ℂ A] in
theorem grows (h : a.Invariant S) {x : A} {z : V}
    (m : ∀ i, a.op i x - z i • x ∈ S) :
    a.Invariant (S ⊔ Submodule.span ℂ {x}) := by
  intro i v p
  obtain ⟨u,k,w,q,rfl⟩ := Submodule.mem_sup.mp p
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp q
  rw [map_add,map_smul]
  apply Submodule.add_mem _ (Submodule.mem_sup_left (h i u k))
  apply Submodule.smul_mem
  exact Submodule.mem_sup.mpr ⟨_,m i,_,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,sub_add_cancel _ _⟩

end Action

end Rank41.Seven

#print axioms Rank41.Seven.Action.modulo
#print axioms Rank41.Seven.Action.grows
