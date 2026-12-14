import NineExpansion

/-! # Contracting the physical rows -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


namespace Model
variable (m : Model t)
def decoded (x : X) : firstSlot r →ₗ[ℂ] Target where
  toFun M := (readAt r.F M.val).comp (m.reduction.comp (m.link.flip x))
  map_add' M N := by
    apply LinearMap.ext
    intro l
    simp only [LinearMap.add_apply,LinearMap.comp_apply,Submodule.coe_add,readAt_eq,
      ← Seven.decodeAt_eq (r := r),map_add]
  map_smul' c M := by
    apply LinearMap.ext
    intro l
    simp only [LinearMap.smul_apply,LinearMap.comp_apply,Submodule.coe_smul,readAt_eq,
      ← Seven.decodeAt_eq (r := r),map_smul,RingHom.id_apply]

def decoder : X →ₗ[ℂ] firstSlot r →ₗ[ℂ] Target where
  toFun := m.decoded
  map_add' x y := by
    refine LinearMap.ext fun M => LinearMap.ext fun l => ?_
    change readAt r.F M.val (m.reduction (m.link l (x+y))) =
      readAt r.F M.val (m.reduction (m.link l x)) + readAt r.F M.val (m.reduction (m.link l y))
    simp only [map_add]
  map_smul' c x := by
    refine LinearMap.ext fun M => LinearMap.ext fun l => ?_
    change readAt r.F M.val (m.reduction (m.link l (c • x))) =
      c • readAt r.F M.val (m.reduction (m.link l x))
    simp only [map_smul]

def response : Source r →ₗ[ℂ] Target := pairWith m.decoder

theorem response_simple (x : X) (M : firstSlot r) (l : X) :
    m.response (simple x M) l = decodeRow r.F M.val (m.reduction (m.link l x)) := by
  rw [response,pair_simple];rfl

def assemble (l : X) : Target →ₗ[ℂ] Mat4 where
  toFun g := Matrix.of fun i => g (m.T (Seven.axis i) l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem assemble_simple (x : X) (M : firstSlot r) (l : X) :
    m.assemble l (m.response (simple x M)) = blocks r.F M.val (m.p (m.link l x)) := by
  ext i j
  change m.response (simple x M) (m.T (Seven.axis i) l) j = _
  rw [m.response_simple,m.link_action,m.reduce_shift]
  rfl


end Model

end Rank41.Nine

#print axioms Rank41.Nine.Model.response_simple
#print axioms Rank41.Nine.Model.assemble_simple
