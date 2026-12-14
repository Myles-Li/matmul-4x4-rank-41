import ExtraImage

/-! # A rank-one first input cannot use exactly a full two-plane of second readings -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
variable {F : Square ℂ (Fin 40)} {M : Mat4}

def lit (F : Square ℂ (Fin 40)) (M : Mat4) :=
  Finset.univ.filter fun i => F.left i M ≠ 0

theorem lit_iff (i : Fin 40) : i ∈ lit F M ↔ F.left i M ≠ 0 := by simp [lit]

theorem isolate (c : Correct F) (a : Function.Surjective (whole F (lit F M)))
    (i) (m : i ∈ lit F M) : F.output i ∈ columnsIn (cols M) := by
  obtain ⟨B,h⟩ := a (Pi.single ⟨i,m⟩ 1)
  have v : F.right i B = 1 := (congrFun h ⟨i,m⟩).trans (Pi.single_eq_same _ _)
  have eq := c M B
  rw [RectangularCompletion.Formula.eval,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),v,mul_one] at eq
  · apply (Submodule.smul_mem_iff _ ((lit_iff i).mp m)).mp
    rw [eq]
    intro x
    rw [← mulVec_mulVec]
    exact cols_mem _ _
  intro j _ ne
  by_cases k : j ∈ lit F M
  · have z : F.right j B = 0 := (congrFun h ⟨j,k⟩).trans
      (Pi.single_eq_of_ne (fun e => ne (congrArg Subtype.val e)) _)
    rw [z,mul_zero,zero_smul]
  rw [not_ne_iff.mp (mt (lit_iff j).mpr k),zero_mul,zero_smul]

theorem no_one (c : Correct F) (m : M.rank = 1)
    (d : finrank ℂ (ground F (lit F M)) = 2)
    (full : freeInputs F (lit F M) = columnsIn (ground F (lit F M))) : False := by
  obtain ⟨eight,sur⟩ := thin_inputs c d full
  have u := few_images c ((dimCols M).trans m) (isolate c sur)
  omega

end Rank41.Extra

#print axioms Rank41.Extra.no_one
