import TwvExpand

/-! # Eight dimensions per new direction exceed the square count -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


variable {E Z : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]


theorem no_fit {F : Mat4 → E →ₗ[ℂ] Z} (hi : Expands r F)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (C : Mat4 →ₗ[ℂ] W →ₗ[ℂ] E) (S : Submodule ℂ (W →ₗ[ℂ] Z))
    (h : ∀ M ∈ firstSlot r, ∀ N ∈ firstSlot r,
      (F M).comp (C N) + (F N).comp (C M) ∈ S)
    (cost : finrank ℂ S + finrank ℂ (firstSlot r ⊓ LinearMap.ker C : Submodule ℂ Mat4) ≤ 38)
    (lo : 7 ≤ finrank ℂ (firstSlot r ⊓ LinearMap.ker C : Submodule ℂ Mat4))
    (up : finrank ℂ (firstSlot r ⊓ LinearMap.ker C : Submodule ℂ Mat4) ≤ 9) : False := by
  let A := (firstSlot r).map C
  have e := balance (firstSlot r) C
  rw [first_dim] at e
  have d : 5 ≤ finrank ℂ A ∧ finrank ℂ A ≤ 7 :=
    (show ∀ a b : ℕ, a+b=14 → 7≤b → b≤9 → 5≤a ∧ a≤7 by intros; omega) _ _ e lo up
  let R : firstSlot r → A := fun M => ⟨C M.val,_,M.property,rfl⟩
  have sur : Function.Surjective R := by
    rintro ⟨_,M,m,rfl⟩
    exact ⟨⟨M,m⟩,rfl⟩
  let T (M : firstSlot r) : A →ₗ[ℂ] W →ₗ[ℂ] Z :=
    ((LinearMap.llcomp ℂ W E Z) (F M.val)).domRestrict A
  have k (a b) : T a (R b) + T b (R a) ∈ S := h _ a.property _ b.property
  have b : Fintype.card (PairsOf (finrank ℂ A)) + 24 < 7 * finrank ℂ A := by
    obtain ⟨l,u⟩ := d
    interval_cases m : finrank ℂ A <;> decide
  obtain ⟨B,t,w⟩ := ordered_space rfl (le_refl _) R sur T S k
  have p := expand_arrays hi A B (fun M m y n => w ⟨M,m⟩ ⟨y,n⟩)
  exact (show ∀ a u s q v : ℕ, a + u = 14 → s + u ≤ 38 → q + 24 < 7 * a → v ≤ s + q → 8 * a ≤ v →
    False by intros;omega) _ _ _ _ _ e cost b t p

end Rank41.Twv

#print axioms Rank41.Twv.no_fit
