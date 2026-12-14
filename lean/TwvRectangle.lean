import TwvSaving

/-! # A rectangular cost after projecting the output -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


abbrev Narrow := Mat ℂ 4 2
abbrev ShortMat := Mat ℂ 2 4

def rightData (r : Radial 40) : Mat4 →ₗ[ℂ] Words 40 := LinearMap.pi r.F.right

theorem raw_right (r : Radial 40) (M B : Mat4) :
    raw r.F M (rightData r B) = M * B := recover r.F r.correct M B

theorem pair_rect (L B : ShortMat) (X : Mat4) :
    pairing (L.transpose * B) X = ∑ i, ∑ j, B i j * (L * X) i j := by
  change ∑ a, ∑ b, (L.transpose * B) a b * X a b = _
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i b => ∑ a, B i b * (L i a * X a b))]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  ring

theorem projected_formula (L : ShortMat) (P : Narrow →ₗ[ℂ] Mat4)
    (Q : Mat4 →ₗ[ℂ] Words 40) (h : ∀ A B, L * raw r.F (P A) (Q B) = A.transpose * B)
    (S : Finset (Fin 40)) (z : ∀ i ∈ S, (∀ A, r.F.left i (P A) = 0) ∨ (∀ B, Q B i = 0)) :
    S.card + 26 ≤ 40 := by
  let W : ShortMat →ₗ[ℂ] Mat4 := mulLeftLinearMap _ ℂ L.transpose
  let G : Formula ℂ 4 2 4 (Fin 40) := ⟨fun i => (r.F.left i).comp P,
    fun i => (pairing (r.F.output i)).comp W,fun i => entries ((LinearMap.proj i).comp Q)⟩
  have eq (A B) : G.eval A B = A * B := by
    ext i j
    let X := Matrix.single i j (1 : ℂ)
    have w : pairing (W B) (raw r.F (P A) (Q X)) = (A * B) i j := by
      change pairing (L.transpose * B) (raw r.F (P A) (Q X)) = _
      rw [pair_rect,h,← pair_rect A.transpose B X,transpose_transpose]
      exact (pairing_single _ _ _ _).trans (mul_one _)
    rw [← w,raw,LinearMap.comp_apply,out]
    simp only [Formula.eval,Matrix.sum_apply,Matrix.smul_apply,LinearMap.coe_mk,
      AddHom.coe_mk,map_sum,map_smul,smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    change r.F.left k (P A) * pairing (r.F.output k) (W B) * (Q X k) =
      (r.F.left k (P A) * Q X k) * pairing (W B) (r.F.output k)
    rw [pairing_swap]
    ring
  obtain ⟨k,H,d,e⟩ := shrink G S (by
    intro i m A B
    rcases z i m with a|b
    · rw [show G.left i A = 0 from a A,zero_mul,zero_smul]
    have v : (LinearMap.proj i).comp Q = 0 := LinearMap.ext b
    rw [show G.output i = 0 by change entries _ = 0; rw [v,map_zero],smul_zero])
  have l := min_two k H (fun A B => (e A B).trans (eq A B))
  rw [Fintype.card_fin] at d
  omega

end Rank41.Twv

#print axioms Rank41.Twv.projected_formula
