import ExtraArc

/-! # A complete two-plane of invisible inputs excludes a rank-one activation -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
open CoefficientRankSum RectangularCompletion
variable {F : Square ℂ (Fin 40)} {D : Submodule ℂ V} {M : Mat4}

theorem few_images (c : Correct F) (d : finrank ℂ D = 1)
    (sub : ∀ i ∈ J, F.output i ∈ columnsIn D) : J.card ≤ 7 := by
  have h : finrank ℂ (ann D) = 3 := by have := ann_dim D; omega
  have p : Rank41.visible (reflect F) (ann D) J = 0 := by
    apply LinearMap.ext
    intro u
    funext i
    change pairing (F.output i) u.val = 0
    rw [sum_columns u.val,map_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [pairing_outer]
    exact ann_iff.mp (u.property _) _ (sub _ i.property _)
  have z : rk (Rank41.visible (reflect F) (ann D) J) = 0 := by
    rw [p,rk,LinearMap.range_zero,finrank_bot]
  exact (line_budget (reflect_correct F c) (by decide) J h (by omega)).2 z

theorem thin_inputs (c : Correct F) (d : finrank ℂ D = 2)
    (h : freeInputs F J = columnsIn D) :
    J.card = 8 ∧ Function.Surjective (whole F J) := by
  have e : LinearMap.ker (whole F J) = freeInputs F J := by
    ext B
    exact ⟨fun a i hi => congrFun (LinearMap.mem_ker.mp a) ⟨i,hi⟩,
      fun a => LinearMap.mem_ker.mpr (funext fun i => a _ i.property)⟩
  have k := (whole F J).finrank_range_add_finrank_ker
  rw [e,h,columns_dim,d,dimM] at k
  have m : J.card ≤ 8 := by
    have a := ann_dim D
    apply plane_cap F.transpose (ann D) (transpose_correct c) (by decide) J (by omega)
    intro i hi
    have y : first F.transpose i = (entries (F.right i)).transpose := by
      ext j w
      change F.right i (Matrix.single j w 1).transpose = _
      rw [transpose_single]
      rfl
    rw [y,rowSpace,transpose_transpose]
    rintro _ ⟨v,rfl⟩
    apply ann_iff.mpr
    intro x hx
    rw [mulVecLin_apply,dotProduct_comm,← read_outer]
    exact (h.ge (outer_columns hx v)) i hi
  have u := (LinearMap.range (whole F J)).finrank_le
  rw [finrank_pi,Fintype.card_coe] at u
  refine ⟨by omega,LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)⟩
  rw [finrank_pi,Fintype.card_coe]
  omega

end Rank41.Extra

#print axioms Rank41.Extra.thin_inputs
#print axioms Rank41.Extra.few_images
