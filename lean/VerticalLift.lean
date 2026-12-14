import VerticalPoint

/-! # A linear choice of first inputs at the distinguished column -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

theorem has_lift : ∃ L : V →ₗ[ℂ] Mat4, (∀ x, L x ∈ firstSlot r) ∧ ∀ x, L x *ᵥ v.z = x := by
  obtain ⟨L,h⟩ := ((atCol v.z).domRestrict (firstSlot r)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr v.onto)
  exact ⟨(firstSlot r).subtype.comp L,fun x => (L x).property,fun x => LinearMap.congr_fun h x⟩

def lift := v.has_lift.choose

theorem lift_mem (x : V) : v.lift x ∈ firstSlot r := v.has_lift.choose_spec.1 x

theorem lift_at (x : V) : v.lift x *ᵥ v.z = x := v.has_lift.choose_spec.2 x

def residual (u : r.pairSpace) : Mat4 →ₗ[ℂ] V :=
  Seven.decodeAt r (t.base u) -
    (Seven.decodeAt r v.s).comp (v.lift.comp (atCol (rowColumn t d.f u))) -
    (Seven.decodeAt r v.w).comp (v.lift.comp (atCol (rowColumn t d.j u)))

theorem residual_at (u : r.pairSpace) (M : Mat4) :
    v.residual u M = decodeRow r.F M (t.base u) -
      decodeRow r.F (v.lift (M *ᵥ rowColumn t d.f u)) v.s -
      decodeRow r.F (v.lift (M *ᵥ rowColumn t d.j u)) v.w := by
  simp only [residual,LinearMap.sub_apply,Seven.decodeAt_eq,LinearMap.comp_apply,atCol_apply]

theorem radial (u : r.pairSpace) (x : V) :
    v.residual u (vecMulVec x r.y) = t.R (vecMulVec x r.y) u := by
  rw [v.residual_at,t.base_decode,t.core_y,outer_apply,outer_apply,column_orthogonal,
    column_orthogonal,zero_smul,map_zero,← Seven.decodeAt_eq,← Seven.decodeAt_eq,
    map_zero,map_zero,sub_zero,sub_zero]

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.residual_at
#print axioms Rank41.Ten.Vertical.radial
