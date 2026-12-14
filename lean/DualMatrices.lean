import MatrixEntries
import InnerDuality

/-! # Matrix annihilators for the bilinear entry pairing -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence


def dualMat : Mat4 →ₗ[ℂ] LabelRead where
  toFun := pairing
  map_add' a b := by
    apply LinearMap.ext
    intro m
    rw [pairing_swap,map_add,pairing_swap m a,pairing_swap m b]
    rfl
  map_smul' c a := by
    apply LinearMap.ext
    intro m
    rw [pairing_swap,map_smul,pairing_swap]
    rfl

def restrictRead (S : Submodule ℂ Mat4) : Mat4 →ₗ[ℂ] (S →ₗ[ℂ] ℂ) :=
  (S.subtype.lcomp ℂ ℂ).comp dualMat

abbrev orthMat (S : Submodule ℂ Mat4) := LinearMap.ker (restrictRead S)

theorem orthMat_iff (S : Submodule ℂ Mat4) (M : Mat4) :
    M ∈ orthMat S ↔ ∀ A ∈ S, pairing M A = 0 :=
  ⟨fun h A ha => LinearMap.congr_fun (show restrictRead S M = 0 from h) ⟨A,ha⟩,
    fun h => LinearMap.ext fun a => h _ a.property⟩

theorem orthMat_dim (S : Submodule ℂ Mat4) :
    finrank ℂ S + finrank ℂ (orthMat S) = 16 := by
  obtain ⟨p,hp⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  have surj : Function.Surjective (restrictRead S) := by
    intro f
    refine ⟨entries (f.comp p),LinearMap.ext fun x => ?_⟩
    change pairing (entries (f.comp p)) x.val = f x
    rw [pairing_entries,LinearMap.comp_apply,show p x.val = x from LinearMap.congr_fun hp x]
  have d := (restrictRead S).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_linearMap,finrank_self,mul_one,dimM] at d
  exact d

theorem orthMat_anti {S T : Submodule ℂ Mat4} (le : S ≤ T) : orthMat T ≤ orthMat S := by
  intro C h
  exact (orthMat_iff _ _).mpr fun A a => (orthMat_iff _ _).mp h A (le a)

theorem orthMat_twice (S : Submodule ℂ Mat4) : orthMat (orthMat S) = S := by
  have incl : S ≤ orthMat (orthMat S) := by
    intro A a
    exact (orthMat_iff _ _).mpr fun C c => (pairing_swap _ _).trans ((orthMat_iff _ _).mp c A a)
  have d := orthMat_dim S
  have e := orthMat_dim (orthMat S)
  exact (Submodule.eq_of_le_of_finrank_le incl (by omega)).symm

end Rank41

#print axioms Rank41.orthMat_dim
#print axioms Rank41.orthMat_twice
