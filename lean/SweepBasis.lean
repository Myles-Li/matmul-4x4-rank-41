import LinkCeiling

/-! # Coordinates for perturbing the radial parameter -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


abbrev Six := Fin 6 → ℂ
abbrev TenSpace := Fin 10 → ℂ

namespace Chart

def slices : Six ≃ₗ[ℂ] t.sliceSpace := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  let _ := finite_part t.sliceSpace
  exact LinearEquiv.ofFinrankEq _ _ (by
    rw [t.dim_slice d.two d.wide,← t.dim_piece,d.live,d.loss];simp [Six])

def coefficients : TenSpace ≃ₗ[ℂ] t.pool := by
  let _ := tensor_finite (n := 40)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Tensor 40)
  exact LinearEquiv.ofFinrankEq _ _ (by rw [d.size];simp [TenSpace])

def row := t.sliceSpace.subtype.comp d.slices.toLinearMap

def term := t.pool.subtype.comp d.coefficients.toLinearMap

theorem row_inj : Function.Injective d.row :=
  t.sliceSpace.subtype_injective.comp d.slices.injective

theorem term_inj : Function.Injective d.term :=
  t.pool.subtype_injective.comp d.coefficients.injective

def family : TenSpace →ₗ[ℂ] V →ₗ[ℂ] Six where
  toFun x := d.slices.symm.toLinearMap.comp ((d.term x).codRestrict t.sliceSpace
    (fun a => ((t.pool_iff _).mp (d.coefficients x).property).2 a))
  map_add' x y := by
    apply LinearMap.ext
    intro a
    apply d.slices.injective
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
      LinearMap.add_apply,map_add]
    apply Subtype.ext
    rfl
  map_smul' c x := by
    apply LinearMap.ext
    intro a
    apply d.slices.injective
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
      LinearMap.smul_apply,map_smul,RingHom.id_apply]
    apply Subtype.ext
    rfl

theorem row_family (x : TenSpace) (a : V) : d.row (d.family x a) = d.term x a :=
  congrArg Subtype.val (d.slices.apply_symm_apply _)

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.row_family
