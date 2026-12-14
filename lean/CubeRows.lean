import MatrixEntries

/-! # Fixed tensors and triangular restrictions -/

noncomputable section
namespace Rank41.Triangular
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


abbrev Cube := V →ₗ[ℂ] Mat4

theorem dim_cube : finrank ℂ Cube = 64 := by
  rw [finrank_linearMap]
  simp [V,V4,Mat4,M4,Mat,finrank_matrix]

def swap (v : V) : Cube →ₗ[ℂ] Mat4 where
  toFun X := Matrix.of fun i => vecMul v (X (Pi.single i 1))
  map_add' X Y := by
    ext i j
    exact congrFun (vecMul_add (X (Pi.single i 1)) (Y (Pi.single i 1)) v) j
  map_smul' c X := by
    ext i j
    exact congrFun (vecMul_smul v c (X (Pi.single i 1))) j

theorem swap_entry (v : V) (X : Cube) (i j : Fin 4) :
    swap v X i j = vecMul v (X (Pi.single i 1)) j := rfl

theorem swap_dot (u v : V) (X : Cube) : vecMul u (swap v X) = vecMul v (X u) := by
  have eq : u = ∑ i, u i • (Pi.single i (1 : ℂ) : V) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change _ = atRow v (X u)
  conv_rhs => rw [eq,map_sum,map_sum]
  funext j
  simp only [vecMul,dotProduct,swap_entry,Finset.sum_apply,map_smul,atRow_apply,
    Pi.smul_apply,smul_eq_mul]

theorem swap_add (a b : V) (X : Cube) :
    swap (a+b) X = swap a X + swap b X := by
  apply Matrix.vecMul_injective
  funext u
  dsimp only
  rw [swap_dot,vecMul_add,swap_dot,swap_dot,add_vecMul]

theorem swap_smul (c : ℂ) (a : V) (X : Cube) :
    swap (c • a) X = c • swap a X := by
  apply Matrix.vecMul_injective
  funext u
  dsimp only
  rw [swap_dot,vecMul_smul,swap_dot,smul_vecMul]

theorem swap_zero (X : Cube) : swap 0 X = 0 := by
  ext i j
  simp [swap_entry]

def rows : Mat4 →ₗ[ℂ] V →ₗ[ℂ] V where
  toFun A := A.vecMulLinear
  map_add' A B := by apply LinearMap.ext; exact (vecMul_add A B)
  map_smul' c A := by apply LinearMap.ext; exact fun x => vecMul_smul x c A

theorem rows_injective : Function.Injective rows :=
  fun _ _ h => Matrix.vecMul_injective (funext fun v => LinearMap.congr_fun h v)

end Rank41.Triangular

#print axioms Rank41.Triangular.swap_dot
