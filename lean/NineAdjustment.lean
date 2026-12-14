import NineSlides

/-! # Solving the mixed contraction equation -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


variable {Y S : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]

omit [FiniteDimensional ℂ Y] [FiniteDimensional ℂ S] in
theorem factor_range {U : Type} [AddCommGroup U] [Module ℂ U] {F : U →ₗ[ℂ] S}
    {G : Y →ₗ[ℂ] S} (h : ∀ y, G y ∈ LinearMap.range F) :
    ∃ g : Y →ₗ[ℂ] U, ∀ y, F (g y) = G y := by
  have k : Function.Surjective F.rangeRestrict := by
    rintro ⟨s,u,e⟩
    exact ⟨u,Subtype.ext e⟩
  obtain ⟨J,j⟩ := F.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr k)
  exact ⟨J.comp (G.codRestrict _ h),fun y =>
    congrArg Subtype.val (LinearMap.congr_fun j (G.codRestrict _ h y))⟩

namespace Slides
variable {L D E : Y →ₗ[ℂ] S} {W : Submodule ℂ S} (h : Slides L D E W)
include h

theorem adjust : ∃ A B : End ℂ Y, (∀ x, L (A x) = D x) ∧
    (∀ x, L (B x) = E x) ∧ ∀ x, E (A x) = D (B x) := by
  obtain ⟨P,p⟩ := factor_range (F := L) (G := D) (fun x => (h.reach x).1)
  obtain ⟨Q,q⟩ := factor_range (F := L) (G := E) (fun x => (h.reach x).2)
  let R := E.comp P - D.comp Q
  obtain ⟨Z,z⟩ := factor_range (F := delta L D E) (G := R) (fun x => by
    rw [h.delta_eq];exact h.compat x _ _ (p x) (q x))
  let U := (LinearMap.ker L).subtype.comp ((LinearMap.fst ℂ _ _).comp Z)
  let V := (LinearMap.ker L).subtype.comp ((LinearMap.snd ℂ _ _).comp Z)
  refine ⟨P-U,Q-V,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · rw [LinearMap.sub_apply,map_sub,p,show L (U x) = 0 from (Z x).1.property,sub_zero]
  · rw [LinearMap.sub_apply,map_sub,q,show L (V x) = 0 from (Z x).2.property,sub_zero]
  have k : E (U x) - D (V x) = E (P x) - D (Q x) := z x
  rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_sub]
  rw [sub_eq_iff_eq_add.mp k.symm]
  abel

omit [FiniteDimensional ℂ S] in
theorem split_defect {a b : Y} (ha : L a = 0) (hb : L b = 0)
    (n : a ≠ 0) (f : b ∉ Submodule.span ℂ {a}) {U : Type} [AddCommGroup U] [Module ℂ U]
    {P : U →ₗ[ℂ] Y} (p : ∀ x, L (P x) = 0) :
    ∃ u v : U →ₗ[ℂ] ℂ, ∀ x, P x = u x • b - v x • a := by
  let Q := (LinearMap.fst ℂ ℂ ℂ).smulRight b - (LinearMap.snd ℂ ℂ ℂ).smulRight a
  obtain ⟨J,j⟩ := factor_range (F := Q) (G := P) fun x => by
    obtain ⟨c,d,k⟩ := Ten.pair_expansion h.two.le ha n hb f (P x) (p x)
    exact ⟨(d,-c),by change d • b - (-c) • a = P x; rw [neg_smul,sub_neg_eq_add,add_comm,k]⟩
  exact ⟨(LinearMap.fst ℂ _ _).comp J,(LinearMap.snd ℂ _ _).comp J,fun x => (j x).symm⟩

end Slides

end Rank41.Nine

#print axioms Rank41.Nine.Slides.adjust
#print axioms Rank41.Nine.Slides.split_defect
