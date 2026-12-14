import TwvChoice

/-! # Choosing the evaluation of largest dimension -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial



open Pencil

def atPoint {X : Type} [AddCommMonoid X] [Module ℂ X]
    (S : Submodule ℂ (V →ₗ[ℂ] X)) (y : V) : Submodule ℂ X :=
  S.map (LinearMap.applyₗ y)

def Peak {X : Type} [AddCommMonoid X] [Module ℂ X]
    (S : Submodule ℂ (V →ₗ[ℂ] X)) (y : V) : Prop :=
  ∀ z, finrank ℂ (atPoint S z) ≤ finrank ℂ (atPoint S y)

section
variable {X : Type} [AddCommMonoid X] [Module ℂ X] (S : Submodule ℂ (V →ₗ[ℂ] X))

def restrictAt : V →ₗ[ℂ] S →ₗ[ℂ] X where
  toFun x := (LinearMap.applyₗ x).domRestrict S
  map_add' y z := LinearMap.ext fun T => map_add T.val y z
  map_smul' c y := LinearMap.ext fun T => map_smul T.val c y

theorem atPoint_eq (y : V) : atPoint S y = LinearMap.range (restrictAt S y) := by
  ext x
  constructor
  · rintro ⟨u,h,rfl⟩; exact ⟨⟨u,h⟩,rfl⟩
  · rintro ⟨u,rfl⟩; exact ⟨_,u.property,rfl⟩

theorem select_linear_monoid {A B : Type} [AddCommMonoid A] [AddCommMonoid B]
    [Module ℂ A] [Module ℂ B] [Module.Finite ℂ A] [Module.Finite ℂ B]
    (P : V →ₗ[ℂ] A →ₗ[ℂ] B) : Selectable
      (fun y => ∀ z, finrank ℂ (LinearMap.range (P z)) ≤ finrank ℂ (LinearMap.range (P y))) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := A)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := B)
  exact @select_linear A B _ _ _ _ _ _ P

theorem peak_selectable [Module.Finite ℂ X] : Selectable (Peak S) := by
  have eq : Peak S = fun y => ∀ z, finrank ℂ (LinearMap.range (restrictAt S z)) ≤
      finrank ℂ (LinearMap.range (restrictAt S y)) := by
    funext y
    apply propext
    apply forall_congr'
    intro z
    rw [atPoint_eq S z,atPoint_eq S y]
  rw [eq]
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  exact select_linear_monoid (restrictAt S)

end

variable {n : ℕ}

def Wide (F : Square ℂ (Fin n)) (y : V) :=
  ∀ i j : Fin n, Peak (X := Datum n) (system F i j) y

theorem select_many {X : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    (S : Fin n → Fin n → Submodule ℂ (V →ₗ[ℂ] X)) :
    Selectable (fun y => ∀ i j, Peak (S i j) y) :=
  all_selectable (fun i y => ∀ j, Peak (S i j) y)
    (fun i => all_selectable (fun j => Peak (S i j)) (fun j => peak_selectable (S i j)))


theorem wide_selectable (F : Square ℂ (Fin n)) : Selectable (Wide F) :=
  select_many (X := Datum n) (n := n) (system F)

end Rank41.Twv

#print axioms Rank41.Twv.wide_selectable
