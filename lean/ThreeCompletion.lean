import PatchBound
import FiberFlip

/-! # Extending a three-dimensional inner product by one complementary line -/

noncomputable section
namespace Rank41.Three
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Restriction Pencil Filter Topology


abbrev Label := Fin 30 ⊕ (Fin 4 × Fin 4) ⊕ Fin 4

def projectMatrix (β k : V) : Mat4 := (1 : Mat4) - vecMulVec k β

theorem skip (β k b : V) (h : β ⬝ᵥ k = 1) :
    post (projectMatrix β k) (vecMulVec k b) = 0 := by
  change ((1 : Mat4) - vecMulVec k β) * vecMulVec k b = 0
  rw [mul_vecMulVec,sub_mulVec,one_mulVec,outer_apply,h,one_smul,sub_self,zero_vecMulVec]

theorem projected (β k : V) (h : β ⬝ᵥ k = 1) (M : Mat4) :
    projectMatrix β k * M ∈ columnsIn (perp β) := by
  intro v
  rw [← mulVec_mulVec,projectMatrix,sub_mulVec,one_mulVec,outer_apply]
  change β ⬝ᵥ (_ - _) = 0
  rw [dotProduct_sub,dotProduct_smul,h,smul_eq_mul,mul_one,sub_self]

variable (G : Square ℂ (Fin 30)) (β k : V) (d : LabelRead)

def extended : Square ℂ Label where
  left := Sum.elim (fun i => ((reflect G.transpose).left i).comp (post (projectMatrix β k)))
    (Sum.elim (fun p => (LinearMap.proj p.1).comp (atRow β)) (fun _ => d))
  right := Sum.elim (reflect G.transpose).right
    (Sum.elim (fun p => Matrix.entryLinearMap ℂ ℂ p.1 p.2) (fun _ => 0))
  output := Sum.elim (reflect G.transpose).output
    (Sum.elim (fun p => vecMulVec k (Pi.single p.2 1)) (fun j => vecMulVec k (Pi.single j 1)))

theorem line_eval (M B : Mat4) :
    (∑ p : Fin 4 × Fin 4, (vecMul β M p.1 * B p.1 p.2) •
       vecMulVec k (Pi.single p.2 1)) = vecMulVec k β * M * B := by
  rw [Fintype.sum_prod_type,vecMulVec_mul,vecMulVec_mul]
  ext a b
  simp only [Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
  change _ = k a * ∑ i, vecMul β M i * B i b
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single b]
  · simp [mul_comm]
  · intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

theorem extends_three (h : β ⬝ᵥ k = 1) (c : CorrectOn G (columnsIn (perp β))) :
    Correct (extended G β k d) := by
  intro M B
  let A := projectMatrix β k * M
  have t : ∀ Z, G.transpose.eval A.transpose Z = A.transpose * Z := by
    intro Z
    rw [Formula.eval_transpose,transpose_transpose,c A (projected _ _ h _),
      transpose_mul,transpose_transpose]
  rw [Formula.eval,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (reflect G.transpose).eval A B +
    ((∑ p : Fin 4 × Fin 4, (vecMul β M p.1 * B p.1 p.2) • vecMulVec k (Pi.single p.2 1)) +
      (∑ j : Fin 4, (d M * 0) • vecMulVec k (Pi.single j 1))) = _
  rw [reflect_at _ A t,line_eval]
  simp only [mul_zero,zero_smul,Finset.sum_const_zero,add_zero,A,projectMatrix,
    Matrix.sub_mul,Matrix.one_mul,sub_add_cancel]

end Rank41.Three

#print axioms Rank41.Three.extends_three
