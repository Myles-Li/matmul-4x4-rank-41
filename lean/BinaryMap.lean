import RankControl

/-! # A binary pencil of linear maps over the complex numbers -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

variable {A B : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]

theorem singular_member (f g : A →ₗ[ℂ] B) (pos : 0 < finrank ℂ A)
    (d : finrank ℂ B ≤ finrank ℂ A) :
    (∃ x, x ≠ 0 ∧ f x = 0) ∨ ∃ (μ : ℂ) (x : A), x ≠ 0 ∧ g x = μ • f x := by
  by_cases inj : Function.Injective f
  · have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) d
    have su := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj
    let E := LinearEquiv.ofBijective f ⟨inj,su⟩
    let _ : Nontrivial A := finrank_pos_iff.mp pos
    obtain ⟨μ,e⟩ := Module.End.exists_eigenvalue (E.symm.toLinearMap.comp g)
    obtain ⟨x,hx⟩ := e.exists_hasEigenvector
    refine Or.inr ⟨μ,x,hx.2,?_⟩
    have p : E.symm (g x) = μ • x := hx.apply_eq_smul
    have h := congrArg E p
    rw [LinearEquiv.apply_symm_apply,map_smul] at h
    exact h
  · rw [injective_iff_map_eq_zero] at inj
    push Not at inj
    obtain ⟨x,hx,ne⟩ := inj
    exact Or.inl ⟨x,ne,hx⟩

end Rank41

#print axioms Rank41.singular_member
