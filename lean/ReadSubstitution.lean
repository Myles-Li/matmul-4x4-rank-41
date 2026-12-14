import Mathlib

/-! Choosing actual formula indices for linear substitution. -/

namespace ReadSubstitution

open Module

variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E] [Fintype ι]

/-- From any separating family of scalar reads choose actual indices
whose joint evaluation is a bijection. -/
theorem pivot_reads (reads : ι → E →ₗ[K] K)
    (separates : ∀ x, (∀ i, reads i x = 0) → x = 0) :
    ∃ pos : Fin (finrank K E) ↪ ι, Function.Bijective (LinearMap.pi (fun j => reads (pos j))) := by
  classical
  obtain ⟨κ,a,ha,hs,hi⟩ := exists_linearIndependent' K reads
  let _ := Fintype.ofInjective a ha
  let pack := LinearMap.pi (fun i => reads (a i))
  have inj : Function.Injective pack := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    apply separates
    intro i
    have mem : reads i ∈ Submodule.span K (Set.range (reads ∘ a)) := by
      rw [hs]
      exact Submodule.subset_span ⟨i,rfl⟩
    refine Submodule.span_induction (p := fun (f : E →ₗ[K] K) _ => f x = 0)
      ?_ rfl ?_ ?_ mem
    · rintro f ⟨j,rfl⟩
      exact congrFun (show pack x = 0 from hx) j
    · intro f g _ _ hf hg
      simp [hf,hg]
    · intro c f _ hf
      simp [hf]
  have card : Fintype.card κ ≤ finrank K E := by
    simpa [Module.finrank_linearMap_self] using hi.fintype_card_le_finrank
  have edim : finrank K E = finrank K (κ → K) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) (by simpa using card)
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank edim).mp inj
  let e : Fin (finrank K E) ≃ κ := (Fintype.equivFinOfCardEq (by simpa using edim.symm)).symm
  refine ⟨⟨a ∘ e,ha.comp e.injective⟩,?_,?_⟩
  · intro x y h
    apply inj
    funext i
    simpa [pack] using congrFun h (e.symm i)
  · intro z
    obtain ⟨x,hx⟩ := onto (fun i => z (e.symm i))
    exact ⟨x,funext (fun j => by simpa [pack] using congrFun hx (e j))⟩

/-- Choose one linear correction on E that kills the pivot reads for all
inputs in X simultaneously, without specializing X to a single value. -/
theorem cancel_reads {X : Type*} [AddCommGroup X] [Module K X]
    (fixed : ι → X →ₗ[K] K) (varying : ι → E →ₗ[K] K)
    (separates : ∀ x, (∀ i, varying i x = 0) → x = 0) :
    ∃ (pos : Fin (finrank K E) ↪ ι) (correction : X →ₗ[K] E),
      ∀ x j, fixed (pos j) x + varying (pos j) (correction x) = 0 := by
  obtain ⟨pos,hpos⟩ := pivot_reads varying separates
  let ev := LinearEquiv.ofBijective (LinearMap.pi (fun j => varying (pos j))) hpos
  let target := -LinearMap.pi (fun j => fixed (pos j))
  refine ⟨pos,ev.symm.toLinearMap.comp target,fun x j => ?_⟩
  have he := congrFun (ev.apply_symm_apply (target x)) j
  change varying (pos j) (ev.symm (target x)) = -fixed (pos j) x at he
  exact add_eq_zero_iff_eq_neg'.mpr he

end ReadSubstitution

#print axioms ReadSubstitution.pivot_reads
#print axioms ReadSubstitution.cancel_reads
