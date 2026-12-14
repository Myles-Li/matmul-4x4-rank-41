import FiberDrop

/-! # Changing which long side is the input of the restriction -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

theorem reflect_at (F : Square ℂ ι) (A : Mat4) (h : ∀ B, F.eval A.transpose B = A.transpose * B) (B : Mat4) :
    (reflect F).eval A B = A * B := by
  ext i j
  have eq := congrArg (pairing B)
    (show out F (send F A.transpose (Matrix.single i j 1)) = A.transpose * Matrix.single i j 1 from h _)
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


theorem flip_input {T : Submodule ℂ Mat4} (c : CorrectOn F T) :
    CorrectOn (reflect F.transpose).transpose (T.map trMat) := by
  rintro _ ⟨B,b,rfl⟩ M
  change (reflect F.transpose).transpose.eval M B.transpose = M * B.transpose
  have a : ∀ Z, F.transpose.eval B.transpose Z = B.transpose * Z := by
    intro Z
    rw [Formula.eval_transpose,transpose_transpose,c B b,transpose_mul,transpose_transpose]
  rw [Formula.eval_transpose,transpose_transpose,reflect_at _ B a,transpose_mul,transpose_transpose]

theorem side_table {T : Submodule ℂ Mat4} (c : CorrectOn F T)
    (h : finrank ℂ (pool F) = 2) : Table (finrank ℂ T) (Fintype.card ι) := by
  have l : T.map trMat ≤ columnsIn (pool F) := by
    rintro _ ⟨B,b,rfl⟩ v
    change B.transpose *ᵥ v ∈ pool F
    rw [mulVec_transpose]
    exact pool_contains F T c b v
  have e := (plane_costs (flip_input c) h l).1
  have nj : Function.Injective (trMat.domRestrict T) :=
    fun _ _ a => Subtype.ext (transpose_injective a)
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj nj] at e
  exact e

end Rank41.Restriction

#print axioms Rank41.Restriction.flip_input
#print axioms Rank41.Restriction.side_table
