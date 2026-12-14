import NineResponse

/-! # The word remaining after evaluation -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


namespace Model
variable (m : Model t)
abbrev shift (a : V) : End ℂ DualX := (m.T a).dualMap

theorem shift_at (a : V) (l : DualX) (x : X) : m.shift a l x = l (m.T a x) := rfl

abbrev evaluation := m.toMotion.dual.evaluation (firstSlot r)

theorem evaluation_at (f : Source r) (l : DualX) :
    m.evaluation f l = ∑ i, (f (m.shift (Seven.axis i) l)).val *ᵥ Seven.axis i :=
  m.toMotion.dual.evaluation_at f l

theorem eval_simple (x : X) (M : firstSlot r) :
    m.evaluation (simple x M) = ∑ i, simple (m.T (Seven.axis i) x) (M.val *ᵥ Seven.axis i) := by
  apply LinearMap.ext
  intro l
  rw [m.evaluation_at,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [simple_apply,simple_apply,Submodule.coe_smul,smul_mulVec,m.shift_at]

def residual (l : X) : (DualX →ₗ[ℂ] V) →ₗ[ℂ] Words 40 :=
  pairWith ((LinearMap.fst ℂ (V →ₗ[ℂ] Words 40) Twv.Form).comp (m.reduction.comp (m.link l)))

theorem residual_at (l : X) (x : X) (v : V) :
    m.residual l (simple x v) = (m.reduction (m.link l x)).1 v := by
  rw [residual,pair_simple];rfl

theorem residual_simple (l : X) (x : X) (M : firstSlot r) :
    m.residual l (m.evaluation (simple x M)) = stack M.val (m.p (m.link l x)) := by
  rw [m.eval_simple,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [m.residual_at,m.pass,m.reduce_shift];rfl


end Model

end Rank41.Nine

#print axioms Rank41.Nine.Model.eval_simple
#print axioms Rank41.Nine.Model.residual_simple
