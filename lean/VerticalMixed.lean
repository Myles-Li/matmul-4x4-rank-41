import VerticalAmbient

/-! # Mixed tensors supported along the vertical direction -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


def multiplyRow (u : Datum 40) : V →ₗ[ℂ] Tensor 40 where
  toFun z := rowTerm z u
  map_add' a b := LinearMap.ext fun c => by
    rw [rowTerm_eq,LinearMap.add_apply,rowTerm_eq,rowTerm_eq,dotProduct_add,add_smul]
  map_smul' c a := LinearMap.ext fun x => by
    rw [rowTerm_eq,LinearMap.smul_apply,rowTerm_eq,dotProduct_smul,smul_assoc]
    rfl

def rowColumn (t : Twv.Frame r) (f : TestForm) := (signal 40 f).comp t.base

theorem column_orthogonal (f : TestForm) (u : r.pairSpace) :
    r.y ⬝ᵥ rowColumn t f u = 0 := by
  rw [rowColumn,LinearMap.comp_apply,signal_dot,pulse_base,t.read_y,map_zero,map_zero]

namespace Vertical
variable (v : Vertical d)

def mixed : r.pairSpace →ₗ[ℂ] Tensor 40 :=
  (pureMap v.z).comp t.base + (multiplyRow v.s).comp (rowColumn t d.f) +
    (multiplyRow v.w).comp (rowColumn t d.j)

theorem mixed_at (u : r.pairSpace) (a : V) :
    v.mixed u a = (a ⬝ᵥ v.z) • t.base u + (a ⬝ᵥ rowColumn t d.f u) • v.s +
      (a ⬝ᵥ rowColumn t d.j u) • v.w := by
  change rowTerm v.z (t.base u) a + rowTerm (rowColumn t d.f u) v.s a +
    rowTerm (rowColumn t d.j u) v.w a = _
  rw [rowTerm_eq,rowTerm_eq,rowTerm_eq]

theorem mixed_at_y (u : r.pairSpace) : v.mixed u r.y = t.base u := by
  rw [v.mixed_at,v.norm,one_smul,column_orthogonal,column_orthogonal,zero_smul,zero_smul,
    add_zero,add_zero]

theorem mixed_inj : Function.Injective v.mixed := by
  intro a b h
  apply t.base_inj
  rw [← v.mixed_at_y,← v.mixed_at_y,h]

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.mixed_at
#print axioms Rank41.Ten.Vertical.mixed_inj
