import SparseDual
import MinorActive

/-! # A pencil through any coefficient of rank at least two -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter

open Pencil Restriction CoefficientRankSum RectangularCompletion
variable {F : Square ℂ (Fin 40)} {D : Submodule ℂ V} {s : Finset (Fin 40)} {z y : V}


theorem tall_partner (B : Mat4) (h : 3 ≤ B.rank) : ∃ C, Eligible B C := by
  obtain ⟨P,sub,d⟩ := subplane (H := cols B) (by rw [dimCols]; omega)
  have q : finrank ℂ (V ⧸ P) = 2 := by
    have p := P.finrank_quotient_add_finrank
    rw [dimV] at p
    omega
  let f : P ≃ₗ[ℂ] (V ⧸ P) := LinearEquiv.ofFinrankEq _ _ (d.trans q.symm)
  obtain ⟨L,hL⟩ := P.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr P.mkQ_surjective)
  obtain ⟨R,hR⟩ := P.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr P.subtype_injective)
  let A := L.comp (f.toLinearMap.comp (R.comp B.mulVecLin))
  let C := A.toMatrix'
  refine ⟨C,⟨by omega,?_,Or.inl h⟩⟩
  intro c
  have su : Function.Surjective (P.mkQ.comp (C - c • B).mulVecLin) := by
    intro y
    obtain ⟨p,rfl⟩ := f.surjective y
    obtain ⟨v,hv⟩ := sub p.property
    refine ⟨v,?_⟩
    change P.mkQ ((A.toMatrix' - c • B) *ᵥ v) = f p
    rw [sub_mulVec,smul_mulVec,LinearMap.toMatrix'_mulVec]
    change P.mkQ (L (f (R (B.mulVecLin v))) - c • B.mulVecLin v) = _
    rw [hv,show R p.val = p from LinearMap.congr_fun hR _,map_sub,map_smul,
      show P.mkQ p.val = 0 from (Submodule.Quotient.mk_eq_zero _).mpr p.property,
      smul_zero,sub_zero]
    exact LinearMap.congr_fun hL _
  have k := Submodule.finrank_map_le P.mkQ (cols (C - c • B))
  have a := LinearMap.range_eq_top.mpr su
  rw [LinearMap.range_comp] at a
  unfold cols at k
  rw [a,finrank_top,q] at k
  exact k

theorem partner (B : Mat4) (h : 2 ≤ B.rank) : ∃ C, Eligible B C := by
  rcases h.eq_or_lt with k|k
  · have d : (1 : Mat4).rank = 4 := by simp
    refine ⟨1 - B,h,?_,Or.inr (by rw [add_sub_cancel,d]; decide)⟩
    intro c
    have x := matrix_rank_add (1 - B - c • B) ((1 + c) • B)
    rw [add_smul,one_smul] at x
    have a : 1 - B - c • B + (B + c • B) = 1 := by abel
    have b := matrix_rank_smul_le (1+c) B
    rw [add_smul,one_smul] at b
    rw [a,d] at x
    omega
  exact tall_partner B k

end Rank41.Minor

#print axioms Rank41.Minor.partner
