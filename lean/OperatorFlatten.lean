import CubeRows

/-! # The first flattening in operator coordinates -/

noncomputable section
namespace Rank41.Triangular
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] (F : Square ℂ ι)

def signal (i : ι) (v : V) : Cube →ₗ[ℂ] ℂ := (pairing (F.output i)).comp (swap v)

omit [Fintype ι] in
theorem eval_signal (i : ι) (v : V) (X : Cube) :
    signal F i v X = ∑ a, ∑ b, ∑ q, (F.output i a b * v q) *
      (X (Pi.single a 1)) q b := by
  change ∑ a, ∑ b, F.output i a b * swap v X a b = _
  simp only [swap_entry,vecMul,dotProduct,Finset.mul_sum,mul_assoc]

omit [Fintype ι] in
theorem entry_outer (i : ι) (u : V) (q : Fin 4) :
    ((first F i).transpose *ᵥ u) q = F.left i (vecMulVec u (Pi.single q 1)) := by
  rw [read_outer',dotProduct_single,mul_one]
  rfl

theorem fixed_product (h : Correct F) (u : V) (a b s t q : Fin 4) :
    ∑ i, (F.output i a b * ((first F i).transpose *ᵥ u) q) * (second F i s t) =
      u a * (Matrix.single s t (1 : ℂ) q b) := by
  have r := congrArg (fun M : Mat4 => M a b)
    (recover _ h (vecMulVec u (Pi.single q 1)) (Matrix.single s t 1))
  rw [vecMulVec_mul,single_vecMul,one_smul,vecMulVec_apply] at r
  change _ = u a * (Matrix.single s t (1 : ℂ) q b) at r
  rw [← r]
  change _ = (∑ i, (send F (vecMulVec u (Pi.single q 1)) (Matrix.single s t 1) i) •
    F.output i) a b
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry_outer,Matrix.smul_apply,smul_eq_mul,send_apply]
  unfold second
  ring

theorem flatten (h : Correct F) (X : Cube) (u : V) :
    X u = ∑ i, signal F i ((first F i).transpose *ᵥ u) X • second F i := by
  ext s t
  have ue : u = ∑ a, u a • (Pi.single a (1 : ℂ) : V) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,eval_signal,Finset.sum_mul]
  conv_rhs =>
    rw [Finset.sum_comm]
    enter [2,a]
    rw [Finset.sum_comm]
    enter [2,b]
    rw [Finset.sum_comm]
  conv_lhs => rw [ue,map_sum,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,Matrix.smul_apply,smul_eq_mul]
  have lift (b q : Fin 4) :
      ∑ i, (F.output i a b * ((first F i).transpose *ᵥ u) q) *
        (X (Pi.single a 1)) q b * second F i s t =
        (u a * Matrix.single s t 1 q b) * (X (Pi.single a 1)) q b := by
    rw [← fixed_product F h u a b s t q,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
  simp only [lift]
  simp [Matrix.single_apply,ite_and]

end Rank41.Triangular

#print axioms Rank41.Triangular.flatten
