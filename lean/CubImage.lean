import CubNoCross

/-! # Projection of the outputs essential to a support -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D : Submodule ℂ V}

def projectCol (H : Submodule ℂ V) : Mat4 →ₗ[ℂ] (columnsIn H →ₗ[ℂ] ℂ) where
  toFun M := (pairing M).domRestrict (columnsIn H)
  map_add' A B := by
    apply LinearMap.ext
    intro X
    change pairing (A+B) X.val = pairing A X.val + pairing B X.val
    rw [pairing_swap,map_add,pairing_swap A,pairing_swap B]
  map_smul' c A := by
    apply LinearMap.ext
    intro X
    change pairing (c • A) X.val = c • pairing A X.val
    rw [pairing_swap,map_smul,pairing_swap A]

theorem pairing_off {M N : Mat4} (m : M ∈ columnsIn D) (n : N ∈ columnsIn (ann D)) :
    pairing M N = 0 := by
  have eq : M = ∑ i : Fin 4, vecMulVec (M *ᵥ Pi.single i 1) (Pi.single i 1) := by
    ext i j
    simp [Matrix.sum_apply,vecMulVec_apply,Pi.single_apply]
  rw [pairing_swap,eq,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [pairing_outer,dotProduct_comm]
  exact ann_iff.mp (n _) _ (m _)

theorem project_col_bound (F : Square ℂ ι) (s : Finset ι)
    (p : columnsIn D ≤ LinearMap.range (out (retain F s))) :
    rk (visible (reflect F) (ann D) s) + 4 * finrank ℂ D ≤ rk (out (retain F s)) := by
  let W := LinearMap.range (out (retain F s))
  let L := (projectCol (ann D)).domRestrict W
  have sub : columnsIn D ≤ (LinearMap.ker L).map W.subtype := by
    intro B b
    exact ⟨⟨B,p b⟩,LinearMap.mem_ker.mpr (LinearMap.ext fun N => pairing_off b N.property),rfl⟩
  have k := Submodule.finrank_mono sub
  rw [columns_dim,Submodule.finrank_map_subtype_eq] at k
  refine le_trans (Nat.add_le_add ?_ k) L.finrank_range_add_finrank_ker.le
  apply read_dimension
  intro i
  have t : F.output i ∈ W := ⟨Pi.single i 1,by simp [out,retain,Pi.single_apply]⟩
  exact ⟨⟨_,t⟩,rfl⟩

end Rank41.Cub

#print axioms Rank41.Cub.project_col_bound
