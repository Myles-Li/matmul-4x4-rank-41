import TrioChoice

/-! # A simultaneous maximal-rank condition including a label from a prescribed group -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}


abbrev AugmentIndex := Selection × Finset (Fin 40) × Fin 40

def extraRead (F : Square ℂ (Fin 40)) (j : AugmentIndex) : V →ₗ[ℂ] Mat4 →ₗ[ℂ] V where
  toFun z := (cut (radical (testsOn F j.2.1))).comp
    ((atRow (entries (F.left j.2.2) *ᵥ z)).comp (project (orthMat (fromMasks F j.1.2.2))))
  map_add' z w := by
    apply LinearMap.ext
    intro M
    simp only [LinearMap.comp_apply,atRow_apply,mulVec_add,add_vecMul,map_add,LinearMap.add_apply]
  map_smul' c z := by
    apply LinearMap.ext
    intro M
    simp only [LinearMap.comp_apply,atRow_apply,mulVec_smul,smul_vecMul,map_smul,
      LinearMap.smul_apply,RingHom.id_apply]

def augmented (F : Square ℂ (Fin 40)) (j : AugmentIndex) :
    V →ₗ[ℂ] Mat4 →ₗ[ℂ] (V × V) × V where
  toFun z := (intrinsic F j.1 z).prod (extraRead F j z)
  map_add' := fun z w => by ext <;> simp
  map_smul' := fun c z => by ext <;> simp

open scoped Matrix.Norms.Elementwise

def Augmented (F : Square ℂ (Fin 40)) := MaximalAt (augmented F)

theorem augmented_selectable (F : Square ℂ (Fin 40)) : Selectable (Augmented F) :=
  choose_ranks (augmented F)

def atLabel (r : Radial 40) (t : ℂ) (j : Fin 40) : AugmentIndex :=
  (index r,r.groupAt t,j)

namespace Five
variable (a : Five r s h k)
include a

theorem extra_split (t : ℂ) (j : Fin 40) (b : V) (M : Mat4) (x : center r h k)
    (m : project (orthMat (fixedPart r)) M - form h k x.val ∈ Block r) :
    extraRead r.F (atLabel r t j) b (form h k x.val) = extraRead r.F (atLabel r t j) b M := by
  let v := entries (r.F.left j) *ᵥ b
  let D := radical (r.nodes t)
  change cut D (vecMul v (project (orthMat (fixedPart r)) (form h k x.val))) =
    cut D (vecMul v (project (orthMat (fixedPart r)) M))
  rw [project_fix (D := orthMat (fixedPart r)) (x := form h k x.val) x.property]
  symm
  rw [← sub_eq_zero,← map_sub,cut_zero,← vecMul_sub]
  exact fun _ g => (a.rows (r.node_first g) (m v)).1

theorem augmented_image (t : ℂ) (j : Fin 40) (z : V) :
    LinearMap.range ((augmented r.F (atLabel r t j) z).comp
      ((form h k).domRestrict (center r h k))) =
      LinearMap.range (augmented r.F (atLabel r t j) z) := by
  apply le_antisymm (LinearMap.range_comp_le_range _ _)
  rintro _ ⟨M,rfl⟩
  obtain ⟨x,e,m⟩ := a.split (project_mem (orthMat (fixedPart r)) M)
  exact ⟨⟨x,e⟩,Prod.ext (Prod.ext (a.evaluate_split r.A z M ⟨x,e⟩ m)
    (a.evaluate_split r.N z M ⟨x,e⟩ m)) (a.extra_split t j z M ⟨x,e⟩ m)⟩

end Five

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.augmented_selectable
#print axioms Rank41.Radial.Quint.Five.augmented_image
