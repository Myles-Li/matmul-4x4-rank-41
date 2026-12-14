import TwvCoordinates

/-! # Dual arrays in the anchor pencil -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


variable {E U : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup U] [Module ℂ U]

namespace Coordinates
variable (C : E →ₗ[ℂ] U →ₗ[ℂ] V)

abbrev Tuples (U : Type) := Fin 4 → U

def array : Tuples U →ₗ[ℂ] E →ₗ[ℂ] Mat4 where
  toFun x :=
    { toFun := fun e => Matrix.of fun i j => C e (x i) j
      map_add' := fun a b => by ext i j; simp
      map_smul' := fun a b => by ext i j; simp }
  map_add' x y := by apply LinearMap.ext; intro e; ext i j; simp
  map_smul' c x := by apply LinearMap.ext; intro e; ext i j; simp

theorem array_at (x : Tuples U) (e : E) (i j : Fin 4) :
    array C x e i j = C e (x i) j := rfl

def measured (M : Mat4) : E →ₗ[ℂ] Tuples U →ₗ[ℂ] ℂ :=
  ((LinearMap.llcomp ℂ (Tuples U) Mat4 ℂ) (pairing M)).comp (array C).flip

theorem measured_at (M : Mat4) (e : E) (x : Tuples U) :
    measured C M e x = ∑ i, (M *ᵥ C e (x i)) i := by
  change pairing M (array C x e) = _
  rfl

theorem in_pencil {A : Submodule ℂ E} {B : Submodule ℂ (Tuples U →ₗ[ℂ] ℂ)}
    (l : ∀ M ∈ firstSlot r, ∀ e ∈ A, measured C M e ∈ B)
    {x : Tuples U} (m : x ∈ LinearMap.ker B.subtype.flip) :
    ∀ e ∈ A, array C x e ∈ orthMat (firstSlot r) := by
  intro e h
  apply (orthMat_iff _ _).mpr
  intro M t
  rw [pairing_swap]
  exact LinearMap.congr_fun (LinearMap.mem_ker.mp m) ⟨_,l M t e h⟩

end Coordinates

end Rank41.Twv

#print axioms Rank41.Twv.Coordinates.measured_at
#print axioms Rank41.Twv.Coordinates.in_pencil
