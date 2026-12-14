import SparseDual
import ChartRanks

/-! # Row ranges on all coordinate kernels at an ordinary point -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

open Pencil Motion Filter

def splitting (U : Submodule ℂ Mat4) : Mat4 →ₗ[ℂ] U :=
  (U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)).choose

theorem splitting_spec (U : Submodule ℂ Mat4) (B : U) :
    splitting U B.val = B :=
  LinearMap.congr_fun (U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)).choose_spec B

def rowRange (U : Submodule ℂ Mat4) : V →ₗ[ℂ] Mat4 →ₗ[ℂ] V where
  toFun y := ((atRow y).domRestrict U).comp (splitting U)
  map_add' y z := by
    apply LinearMap.ext
    exact fun B => add_vecMul (splitting U B).val y z
  map_smul' c y := by
    apply LinearMap.ext
    exact fun B => smul_vecMul c y (splitting U B).val

open scoped Matrix.Norms.Elementwise

abbrev Ordinary (F : Square ℂ ι) (y : V) :=
  MaximalAt (X := Mat4) (Y := V) (fun s => rowRange (freeInputs F s)) y

omit [Fintype ι] in
theorem Ordinary.all_rows {y : V} (o : Ordinary F y) (s : Finset ι)
    (B : freeInputs F s) (z : vecMul y B.val = 0) (w : V) :
    vecMul w B.val ∈ LinearMap.range ((atRow y).domRestrict (freeInputs F s)) := by
  let U := freeInputs F s
  have m : ∀ᶠ t : ℂ in cofinite, rk (rowRange U w - t • rowRange U y) ≤ rk (rowRange U y) := by
    refine Eventually.of_forall fun t => ?_
    rw [← map_smul,← map_sub]
    exact o s _
  have e : rowRange U y B.val = 0 := by
    change vecMul y (splitting _ B.val).val = 0
    rwa [splitting_spec]
  obtain ⟨A,hA⟩ := vary_kernel _ _ m e
  refine ⟨splitting U A,?_⟩
  change vecMul y (splitting U A).val = vecMul w (splitting U B.val).val at hA
  rw [splitting_spec] at hA
  exact hA

omit [Fintype ι] in
theorem Ordinary.ten {y : V} (o : Ordinary F y) (hy : y ≠ 0) (s : Finset ι)
    (a : 7 ≤ finrank ℂ (freeInputs F s ⊓ RowsOff y : Submodule ℂ Mat4)) :
    10 ≤ finrank ℂ (freeInputs F s) := by
  let U := freeInputs F s
  let L := (atRow y).domRestrict U
  have eq : (LinearMap.ker L).map U.subtype = U ⊓ RowsOff y := by
    rw [← Submodule.map_comap_subtype]
    rfl
  have c := L.finrank_range_add_finrank_ker
  rw [← eq,Submodule.finrank_map_subtype_eq] at a
  have p : (LinearMap.ker L).map U.subtype ≤ rowsIn (LinearMap.range L) ⊓ RowsOff y := by
    rintro _ ⟨B,h,rfl⟩
    exact ⟨o.all_rows s B h,h⟩
  have b := (Submodule.finrank_mono p).trans (row_capacity _ hy)
  rw [Submodule.finrank_map_subtype_eq] at b
  exact (show ∀ a b c : ℕ, 7 ≤ a → a ≤ 3*b → b+a=c → 10 ≤ c by intros; omega) _ _ _ a b c

end Rank41.Restriction

#print axioms Rank41.Restriction.Ordinary.ten
