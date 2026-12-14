import RationalFormulaBridge

/-! Transfer an actual rational multiplication formula, at unchanged length,
to arbitrary complex inputs by testing the two bilinear maps on matrix units. -/

namespace LowerBoundScalarExtension

open RectangularCompletion RationalFormulaBridge
open OMA.S_aist_rank_4x4_matrix_multiplication_char0

variable {K E : Type*} [Field K] [Field E] {m n p : ℕ}
variable {ι : Type*} [Fintype ι]

def asBilinear (F : Formula K m n p ι) :
    Mat K m n →ₗ[K] Mat K n p →ₗ[K] Mat K m p :=
  ∑ i, (F.left i).smulRight ((F.right i).smulRight (F.output i))

theorem asBilinear_apply (F : Formula K m n p ι) (A B) :
    asBilinear F A B = F.eval A B := by
  simp [asBilinear, Formula.eval, LinearMap.sum_apply, smul_smul]

def extendRead (φ : K →+* E) (f : Mat K m n →ₗ[K] K) : Mat E m n →ₗ[E] E :=
  read (fun i j => φ (f (Matrix.single i j 1)))

theorem extendRead_single (φ : K →+* E) (f : Mat K m n →ₗ[K] K) (i j) :
    extendRead φ f (Matrix.single i j 1) = φ (f (Matrix.single i j 1)) := by
  classical
  simp [extendRead, read_apply, Fintype.sum_prod_type, Matrix.single_apply, mul_ite, ite_and]

def extendFormula (φ : K →+* E) (F : Formula K m n p ι) : Formula E m n p ι where
  left i := extendRead φ (F.left i)
  right i := extendRead φ (F.right i)
  output i := (F.output i).map φ

theorem extendFormula_correct (φ : K →+* E) (F : Formula K m n p ι)
    (h : ∀ A B, F.eval A B = A * B) :
    ∀ A B, (extendFormula φ F).eval A B = A * B := by
  classical
  have equality : asBilinear (extendFormula φ F) = mulLinearMap E := by
    apply (Matrix.stdBasis E (Fin m) (Fin n)).ext
    rintro ⟨i, j⟩
    apply (Matrix.stdBasis E (Fin n) (Fin p)).ext
    rintro ⟨k, l⟩
    simp only [Matrix.stdBasis_eq_single, asBilinear_apply]
    ext o z
    have entry := congrArg (fun C : Mat K m p => φ (C o z))
      (h (Matrix.single i j 1) (Matrix.single k l 1))
    simp only [Formula.eval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, map_sum, map_mul, Matrix.single_apply, apply_ite φ,
      map_one, map_zero] at entry
    simpa [Formula.eval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, extendFormula,
      extendRead_single, Matrix.mul_apply, Matrix.single_apply] using entry
  intro A B
  rw [← asBilinear_apply, equality]
  rfl

theorem complex_formula_of_catalogue {r : ℕ} (h : HasRankDecomposition r) :
    ∃ F : Formula ℂ 4 4 4 (Fin r), ∀ A B, F.eval A B = A * B := by
  obtain ⟨F, hF⟩ := (hasRankDecomposition_iff_formula r).1 h
  exact ⟨extendFormula (algebraMap ℚ ℂ) F,
    extendFormula_correct (algebraMap ℚ ℂ) F hF⟩

end LowerBoundScalarExtension

#print axioms LowerBoundScalarExtension.extendFormula_correct
#print axioms LowerBoundScalarExtension.complex_formula_of_catalogue
