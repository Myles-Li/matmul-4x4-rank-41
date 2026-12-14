import LinkResponse

/-! # Evaluation and the residual word -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t} (m : Model d)


namespace Model

def shift (a : V) : End ℂ DualX := (m.B a).dualMap

theorem shift_at (a : V) (l : DualX) (x : X) : m.shift a l x = l (m.B a x) := rfl

def evaluation : Source r →ₗ[ℂ] Target where
  toFun f := ∑ i, ((atCol (Seven.axis i)).comp (firstSlot r).subtype).comp
    (f.comp (m.shift (Seven.axis i)))
  map_add' f g := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.comp_apply,map_add,
      Finset.sum_add_distrib]
  map_smul' c f := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,map_smul,
      RingHom.id_apply,Finset.smul_sum]

theorem evaluation_at (f : Source r) (l : DualX) :
    m.evaluation f l = ∑ i, (f (m.shift (Seven.axis i) l)).val *ᵥ Seven.axis i := by
  change (∑ i, ((atCol (Seven.axis i)).comp (firstSlot r).subtype).comp
    (f.comp (m.shift (Seven.axis i)))) l = _
  rw [LinearMap.sum_apply]
  rfl

theorem eval_simple (x : X) (M : firstSlot r) :
    m.evaluation (simple x M) = ∑ i, simple (m.B (Seven.axis i) x) (M.val *ᵥ Seven.axis i) := by
  apply LinearMap.ext
  intro l
  rw [m.evaluation_at,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [simple_apply,simple_apply,Submodule.coe_smul,smul_mulVec,m.shift_at]

def residual (l : DualX) : Target →ₗ[ℂ] Words 40 :=
  pairWith ((LinearMap.fst ℂ (V →ₗ[ℂ] Words 40) Twv.Form).comp (m.reduction.comp (m.link l)))

theorem residual_at (l : DualX) (x : X) (v : V) :
    m.residual l (simple x v) = (m.reduction (m.link l x)).1 v := by
  rw [residual,pair_simple];rfl

theorem residual_simple (l : DualX) (x : X) (M : firstSlot r) :
    m.residual l (m.evaluation (simple x M)) = stack M.val (m.p (m.link l x)) := by
  rw [m.eval_simple,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [m.residual_at,(m.fits l).pass,m.reduce_shift];rfl

end Model

end Rank41.Ten

#print axioms Rank41.Ten.Model.eval_simple
#print axioms Rank41.Ten.Model.residual_simple
