import InnerColumns
import ReflectSquare
import SeparateSupports

/-! # Row and column dimensions of a matrix subspace -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable (D H : Submodule ℂ V) (U : Submodule ℂ Mat4)

def rowTest (v : V) : H →ₗ[ℂ] ℂ := (dotLeft v).domRestrict H

def testRows : V →ₗ[ℂ] H →ₗ[ℂ] ℂ where
  toFun := rowTest H
  map_add' a b := by
    apply LinearMap.ext
    intro x
    exact add_dotProduct a b x.val
  map_smul' c a := by
    apply LinearMap.ext
    intro x
    exact smul_dotProduct c a x.val

theorem block_bound (left : U ≤ columnsIn D) (right : U ≤ rowsIn H) :
    finrank ℂ U ≤ finrank ℂ H * finrank ℂ D := by
  let L := contain (applyMat.domRestrict U) D (fun M => left M.property)
  have inj : Function.Injective L := by
    intro M N eq
    apply Subtype.ext
    apply applyMat_inj
    apply LinearMap.ext
    intro v
    exact congrArg (fun x : D => x.val) (LinearMap.congr_fun eq v)
  have kills (B : U) : LinearMap.ker (testRows H) ≤ LinearMap.ker (L B) := by
    intro v hv
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change B.val *ᵥ v = 0
    apply dot_tests
    intro a
    rw [dotProduct_mulVec,dotProduct_comm]
    exact LinearMap.congr_fun (show testRows H v = 0 from hv)
      ⟨_,right B.property a⟩
  have b := rk_vanish L _ kills
  rw [rk,LinearMap.finrank_range_of_inj inj] at b
  have c := Submodule.finrank_le (LinearMap.range (testRows H))
  rw [finrank_linearMap,finrank_self,mul_one] at c
  have d := (testRows H).finrank_range_add_finrank_ker
  exact b.trans (Nat.mul_le_mul_right _ (by omega))

theorem covers_block (h : ∀ x : V, ∀ u ∈ H, vecMulVec x u ∈ U) :
    4 * finrank ℂ H ≤ finrank ℂ U := by
  let L := trMat.domRestrict (columnsIn H)
  have inj : Function.Injective L := by
    intro M N eq
    exact Subtype.ext (Matrix.transpose_injective eq)
  have sub : LinearMap.range L ≤ U := by
    rintro _ ⟨B,rfl⟩
    have eq : L B = ∑ i : Fin 4, vecMulVec (Pi.single i 1)
        (B.val *ᵥ Pi.single i 1) := by
      ext i j
      simp [Matrix.sum_apply,vecMulVec_apply,Pi.single_apply]
      rfl
    rw [eq]
    exact U.sum_mem fun i _ => h _ _ (B.property _)
  have a := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj,columns_dim] at a
  exact a

end Rank41

#print axioms Rank41.block_bound
#print axioms Rank41.covers_block
