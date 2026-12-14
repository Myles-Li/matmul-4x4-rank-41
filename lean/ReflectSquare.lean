import MatrixEntries

/-! # Reflecting a square formula over the first factor -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] (F : Square ℂ ι)

def trMat : Mat4 →ₗ[ℂ] Mat4 where
  toFun := Matrix.transpose
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def reflect : Square ℂ ι :=
  ⟨fun i => (F.left i).comp trMat,fun i => pairing (F.output i),fun i => second F i⟩

omit [Fintype ι] in
theorem reflect_first (i : ι) : first (reflect F) i = (first F i).transpose := by
  ext a b
  change F.left i (Matrix.single a b 1).transpose = F.left i (Matrix.single b a 1)
  rw [Matrix.transpose_single]

omit [Fintype ι] in
theorem reflect_rank (i : ι) : (first (reflect F) i).rank = (first F i).rank := by
  rw [reflect_first,Matrix.rank_transpose]

theorem pairing_shift (A B C : Mat4) :
    pairing C (A * B) = pairing B (A.transpose * C) := by
  change ∑ i, ∑ j, C i j * (A * B) i j = ∑ k, ∑ j, B k j * (A.transpose * C) k j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun k j => ∑ i, B k j * (A i k * C i j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem reflect_correct (h : Correct F) : Correct (reflect F) := by
  intro A B
  ext i j
  have eq := congrArg (pairing B)
    (recover F h A.transpose (Matrix.single i j 1))
  rw [pairing_shift,Matrix.transpose_transpose,pairing_swap,pairing_swap (Matrix.single i j 1),
    pairing_single,mul_one] at eq
  rw [← eq,pairing_swap,out]
  simp only [Formula.eval,Matrix.sum_apply,Matrix.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,
    map_sum,map_smul,smul_eq_mul,send_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  change F.left k A.transpose * pairing (F.output k) B * F.right k (Matrix.single i j 1) =
    F.left k A.transpose * F.right k (Matrix.single i j 1) * pairing B (F.output k)
  rw [pairing_swap]
  ring

end Rank41

#print axioms Rank41.reflect_correct
