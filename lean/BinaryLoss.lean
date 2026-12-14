import BinaryMap

/-! # A singular member after dividing by the shared kernel -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {X Y : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] [Module.Finite ℂ Y]

theorem low_pencil (D : Submodule ℂ X) (f g : X →ₗ[ℂ] Y)
    (a : D ≤ LinearMap.ker f) (b : D ≤ LinearMap.ker g)
    (pos : 0 < finrank ℂ Y) (dim : finrank ℂ X ≤ finrank ℂ D + finrank ℂ Y) :
    finrank ℂ (LinearMap.range f) < finrank ℂ Y ∨
    ∃ t : ℂ, ∃ z : Y, ∀ x, g x ≠ z + t • f x := by
  let : AddCommGroup X := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup Y := Module.addCommMonoidToAddCommGroup ℂ
  let F := D.liftQ f a
  let G := D.liftQ g b
  have q := D.finrank_quotient_add_finrank
  have hin (h : Function.Surjective f) : Function.Surjective F := by
    intro y; obtain ⟨x,rfl⟩ := h y; exact ⟨D.mkQ x,rfl⟩
  by_cases lt : rk f < finrank ℂ Y
  · exact Or.inl lt
  have s : Function.Surjective f := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (le_of_not_gt lt)))
  have d := LinearMap.finrank_le_finrank_of_surjective (hin s)
  have eq : finrank ℂ (X ⧸ D) = finrank ℂ Y := by omega
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr (hin s)
  rcases singular_member F G (by omega) eq.ge with ⟨x,nx,z⟩ | ⟨t,x,nx,e⟩
  · exact (nx (inj (z.trans (map_zero F).symm))).elim
  have fail : ¬ Function.Surjective (G - t • F) := by
    intro up
    exact nx ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr up
      ((sub_eq_zero.mpr e).trans (map_zero _).symm))
  obtain ⟨z,h⟩ := not_forall.mp fail
  refine Or.inr ⟨t,z,fun u k => h ⟨D.mkQ u,?_⟩⟩
  exact sub_eq_iff_eq_add.mpr k

end Rank41.Restriction

#print axioms Rank41.Restriction.low_pencil
