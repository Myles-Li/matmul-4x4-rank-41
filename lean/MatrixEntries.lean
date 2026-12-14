import ColumnMaps

/-! # Coordinates of reads and ordinary matrix duality -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


abbrev Mat4 := M4 ℂ
abbrev LabelRead := Read4 ℂ

def entries : LabelRead →ₗ[ℂ] Mat4 where
  toFun a := Matrix.of fun i j => a (Matrix.single i j 1)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def pairing (M : Mat4) : LabelRead where
  toFun A := ∑ i, ∑ j, M i j * A i j
  map_add' A B := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      mul_left_comm _ _ _

@[simp] theorem pairing_single (M : Mat4) (i j : Fin 4) (a : ℂ) :
    pairing M (Matrix.single i j a) = M i j * a := by
  change ∑ k, ∑ l, M k l * Matrix.single i j a k l = _
  simp [Matrix.single_apply,ite_and]

theorem entries_pairing (M : Mat4) : entries (pairing M) = M := by
  ext i j
  exact (pairing_single M i j 1).trans (mul_one _)

theorem pairing_entries (a : LabelRead) : pairing (entries a) = a := by
  apply LinearMap.ext
  intro M
  induction M using Matrix.induction_on with
  | h_add U V hu hv => rw [map_add,map_add,hu,hv]
  | h_std_basis i j t =>
    rw [pairing_single]
    change a (Matrix.single i j 1) * t = _
    rw [mul_comm,← smul_eq_mul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]

theorem entries_inj : Function.Injective entries :=
  Function.LeftInverse.injective pairing_entries

theorem pairing_swap (A B : Mat4) : pairing A B = pairing B A := by
  change ∑ i, ∑ j, A i j * B i j = ∑ i, ∑ j, B i j * A i j
  simp [mul_comm]

theorem pairing_outer (A : Mat4) (x y : V) :
    pairing A (vecMulVec x y) = x ⬝ᵥ (A *ᵥ y) := by
  change ∑ i, ∑ j, A i j * (x i * y j) = _
  simp only [dotProduct,mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem read_outer (a : LabelRead) (x y : V) :
    a (vecMulVec x y) = x ⬝ᵥ (entries a *ᵥ y) := by
  rw [← pairing_outer,pairing_entries]

theorem read_outer' (a : LabelRead) (x y : V) :
    a (vecMulVec x y) = (entries a).transpose *ᵥ x ⬝ᵥ y := by
  rw [read_outer,dotProduct_mulVec,mulVec_transpose]

variable {ι : Type} (F : Square ℂ ι)

theorem first_entries (i : ι) : first F i = entries (F.left i) := rfl
theorem second_entries (i : ι) : second F i = entries (F.right i) := rfl

theorem rank_of_first (i : ι) :
    rk (applyMat (entries (F.left i))) = (first F i).rank := rfl

end Rank41

#print axioms Rank41.read_outer
#print axioms Rank41.pairing_entries
