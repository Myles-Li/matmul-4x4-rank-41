import ColumnExclusion
import TwoRows

/-! # Every aligned input requires four independent quotient directions -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


variable {z : perp r.y} {u v : V}
theorem gamma_cap (o : r.Regular) (size : n ≤ 40) (_c : r.Covered)
    (nz : z ≠ 0) (nu : u ≠ 0) (al : r.Aligned z u v) :
    finrank ℂ (r.Γ z u) ≤ 6 := by
  by_contra! l
  let U := LinearMap.range (r.firstOf z u)
  have dim : finrank ℂ U = finrank ℂ (r.Γ z u) := LinearMap.finrank_range_of_inj (r.first_inj z u)
  obtain ⟨L,hL⟩ := (send r.F r.X).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr r.xinj)
  let H := L.comp (pack r.F (vecMulVec z.val u))
  have act (x : r.Γ z u) : H (r.firstOf z u x) = r.secondOf z u x := by
    change L (send r.F (r.firstOf z u x) (vecMulVec z.val u)) = _
    rw [r.word_eq]
    exact LinearMap.congr_fun hL _
  suffices a : n = 40 ∧ finrank ℂ U = 7 ∧ Thirty from Three.no_thirty a.2.2
  apply r.support_kernel o size (r.missing z u) U.subtype (H.domRestrict U)
    U.subtype_injective _ nz
  · rintro ⟨_,x,rfl⟩
    exact kill_z x.val.1
  · rintro ⟨_,x,rfl⟩
    change vecMul r.y (H (r.firstOf z u x)) = 0
    rw [act]
    exact x.val.2.property
  · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    change r.firstOf z u x * H (r.firstOf z u y) =
      r.firstOf z u y * H (r.firstOf z u x)
    rw [act,act,r.crosses]
  · exact r.two_in_fiber nz nu al
  · rintro ⟨_,x,rfl⟩
    change H (r.firstOf z u x) ∈ _
    rw [act]
    exact r.missing_word _ _ (r.word_eq z u x).symm
  · rintro ⟨_,x,rfl⟩ hx i hi
    have w := r.word_eq z u x
    rw [(act x).symm.trans hx,map_zero] at w
    by_cases e : i ∈ r.I
    · exact loses x.val.1 _ (r.silent i e)
    exact (mul_eq_zero.mp (congrFun w i)).resolve_right
      (fun t => hi ((r.missing_iff i).mpr ⟨t,e⟩))
  · exact (show 7 ≤ _ from l).trans dim.ge
  · rintro ⟨_,x,rfl⟩
    exact loses x.val.1


structure Projection where
  π : Word ℂ (Fin n) →ₗ[ℂ] V
  detects : ∀ w ∈ r.simult, π w = 0 ↔ w ∈ r.realWords

theorem projection_exists (d : finrank ℂ r.simult = 16) : Nonempty r.Projection := by
  have e : finrank ℂ r.extra = 4 := by have h := r.dim_extra; omega
  let L : r.extra ≃ₗ[ℂ] V := LinearEquiv.ofFinrankEq _ _ (e.trans dimV.symm)
  obtain ⟨p,h⟩ := r.simult.subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let A : r.simult →ₗ[ℂ] V := L.toLinearMap.comp r.classMap.rangeRestrict
  refine ⟨A.comp p,fun w hw => ?_⟩
  have h' : p w = (⟨w,hw⟩ : r.simult) := LinearMap.congr_fun h ⟨w,hw⟩
  rw [LinearMap.comp_apply,h']
  change L (r.classMap.rangeRestrict ⟨w,hw⟩) = 0 ↔ _
  rw [map_eq_zero_iff _ L.injective]
  exact Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero _)

theorem feed_sim (al : r.Aligned z u v) (M : r.allowed z) :
    send r.F M.val (vecMulVec z.val u) ∈ r.simult := by
  refine ⟨feed_mem M u,?_⟩
  change r.decode r.P (send r.F M.val (vecMulVec z.val u)) = 0
  rw [r.exchange_pair al M.val (loses M),kill_outer M]

variable {r} (P : r.Projection)

def Projection.phi (z : perp r.y) (u : V) :=
  (P.π.comp (pack r.F (vecMulVec z.val u))).domRestrict (r.allowed z)

theorem Projection.onto (o : r.Regular) (size : n ≤ 40) (g : r.Covered)
    (nz : z ≠ 0) (nu : u ≠ 0) (al : r.Aligned z u v) :
    Function.Surjective (P.phi z u) := by
  have l : (LinearMap.ker (P.phi z u)).map (r.allowed z).subtype ≤
      LinearMap.range (r.firstOf z u) := by
    rintro _ ⟨M,m,rfl⟩
    obtain ⟨B,hB,e⟩ := (P.detects _ (r.feed_sim al M)).mp m
    have k : ((M,⟨B,hB⟩) : r.allowed z × r.U) ∈ r.Γ z u := by
      change r.feed z u M + -r.xWord ⟨B,hB⟩ = 0
      rw [← sub_eq_add_neg,sub_eq_zero]
      exact Subtype.ext e.symm
    exact ⟨⟨_,k⟩,rfl⟩
  have a := Submodule.finrank_mono l
  rw [Submodule.finrank_map_subtype_eq,LinearMap.finrank_range_of_inj (r.first_inj z u)] at a
  have b := a.trans (r.gamma_cap o size g nz nu al)
  have c := (P.phi z u).finrank_range_add_finrank_ker
  have d := r.allowed_large g z
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top,dimV]
  omega

end Rank41.Radial

#print axioms Rank41.Radial.gamma_cap
#print axioms Rank41.Radial.projection_exists
#print axioms Rank41.Radial.Projection.onto
