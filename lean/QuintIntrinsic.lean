import QuintDecomposition

/-! # A maximal-rank condition independent of the transverse basis -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}


variable {X : Type} [AddCommGroup X] [Module ℂ X]

def project (D : Submodule ℂ X) : X →ₗ[ℂ] X :=
  D.subtype.comp (D.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype D)).choose

theorem project_mem (D : Submodule ℂ X) (x : X) : project D x ∈ D :=
  ((D.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype D)).choose x).property

theorem project_fix {D : Submodule ℂ X} {x : X} (t : x ∈ D) : project D x = x :=
  congrArg Subtype.val (LinearMap.congr_fun
    (D.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype D)).choose_spec ⟨x,t⟩)

def cut (D : Submodule ℂ X) : X →ₗ[ℂ] X := LinearMap.id - project D

theorem cut_zero (D : Submodule ℂ X) (x : X) : cut D x = 0 ↔ x ∈ D := by
  change x - project D x = 0 ↔ _
  exact ⟨fun h => (sub_eq_zero.mp h).symm ▸ project_mem D x,
    fun h => sub_eq_zero.mpr (project_fix h).symm⟩

def evaluate (D : Submodule ℂ Mat4) (a : LabelRead) : V →ₗ[ℂ] Mat4 →ₗ[ℂ] V where
  toFun z := (cut (radical D)).comp ((atRow (entries a *ᵥ z)).comp (project (orthMat D)))
  map_add' z w := by
    apply LinearMap.ext
    intro M
    simp only [LinearMap.comp_apply,atRow_apply,mulVec_add,add_vecMul,map_add,LinearMap.add_apply]
  map_smul' c z := by
    apply LinearMap.ext
    intro M
    simp only [LinearMap.comp_apply,atRow_apply,mulVec_smul,smul_vecMul,map_smul,
      LinearMap.smul_apply,RingHom.id_apply]

abbrev Selection := Fin 40 × Fin 40 × Set (Finset (Fin 40))

def intrinsic (F : Square ℂ (Fin 40)) (j : Selection) : V →ₗ[ℂ] Mat4 →ₗ[ℂ] V × V :=
  let D := fromMasks F j.2.2
  { toFun z := (evaluate D (F.left j.1) z).prod (evaluate D (F.left j.2.1) z)
    map_add' := fun z w => by ext <;> simp
    map_smul' := fun c z => by ext <;> simp }

open scoped Matrix.Norms.Elementwise

def Maximal (F : Square ℂ (Fin 40)) := MaximalAt (intrinsic F)

theorem selectable (F : Square ℂ (Fin 40)) : Selectable (Maximal F) :=
  choose_ranks (intrinsic F)

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.cut_zero
#print axioms Rank41.Radial.Quint.selectable
