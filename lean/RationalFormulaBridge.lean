import GeneralLowerBound
import RectangularCompletion

/-!
# Rational coefficient tables and bilinear formulas

Both descriptions index products by the very same type. Passing from a
linear read to its coefficient table amounts to evaluating it on matrix
units. This works for all finite rectangle sizes, including zero.
-/

namespace RationalFormulaBridge

open RectangularCompletion
open OMA.S_aist_rank_4x4_matrix_multiplication_char0

variable {K : Type*} [Field K] {m n : ℕ}

/-- The linear form with the indicated table of coefficients. -/
def read (a : Fin m → Fin n → K) : Mat K m n →ₗ[K] K :=
  ∑ z : Fin m × Fin n, a z.1 z.2 • Matrix.entryLinearMap K K z.1 z.2

theorem read_apply (a : Fin m → Fin n → K) (A : Mat K m n) :
    read a A = ∑ z : Fin m × Fin n, a z.1 z.2 * A z.1 z.2 := by
  simp [read, LinearMap.sum_apply]

/-- Evaluations on individual matrix units reconstruct any linear read. -/
theorem linear_read_coordinates (f : Mat K m n →ₗ[K] K) (A : Mat K m n) :
    f A = ∑ z : Fin m × Fin n, f (Matrix.single z.1 z.2 1) * A z.1 z.2 := by
  have expansion : A = ∑ z : Fin m × Fin n, A z.1 z.2 • Matrix.single z.1 z.2 (1 : K) := by
    rw [Fintype.sum_prod_type]
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single A
  calc
    f A = f (∑ z : Fin m × Fin n, A z.1 z.2 • Matrix.single z.1 z.2 1) :=
      congrArg f expansion
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- The catalogue proposition and the matrix-valued formula proposition
are equivalent at each length R, with no padding or change of field. -/
theorem hasRankDecomposition_iff_formula (R : ℕ) :
    HasRankDecomposition R ↔ ∃ F : Formula ℚ 4 4 4 (Fin R),
      ∀ A B, F.eval A B = A * B := by
  constructor
  · rintro ⟨α, β, γ, h⟩
    let F : Formula ℚ 4 4 4 (Fin R) :=
      ⟨fun r => read (α r), fun r => read (β r), fun r => Matrix.of (γ r)⟩
    refine ⟨F, fun A B => ?_⟩
    ext i k
    rw [h A B i k, Formula.eval, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro r _
    change read (α r) A * read (β r) B * γ r i k = _
    rw [read_apply (α r) A, read_apply (β r) B]
    ring
  · rintro ⟨F, h⟩
    refine ⟨fun r i j => F.left r (Matrix.single i j 1),
      fun r i j => F.right r (Matrix.single i j 1), F.output, ?_⟩
    intro A B i k
    have he := congrArg (fun C : Mat ℚ 4 4 => C i k) (h A B).symm
    simp only [Formula.eval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at he
    rw [he]
    apply Finset.sum_congr rfl
    intro r _
    rw [← linear_read_coordinates, ← linear_read_coordinates]
    ring

end RationalFormulaBridge

#print axioms RationalFormulaBridge.hasRankDecomposition_iff_formula
