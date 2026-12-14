import DoubleModel

/-! # Recovery of the tensors in fixed coordinates -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


variable {U : Type} [AddCommMonoid U] [Module ℂ U] (e : X ≃ₗ[ℂ] U)
    (T : V →ₗ[ℂ] End ℂ U)

theorem change_unit {b : V} (u : ∀ x, T b x = x) (x : X) :
    change e T b x = x := e.injective ((change_eval e T b x).trans (u _))

theorem change_comm (h : ∀ a b x, T a (T b x) = T b (T a x)) (a b : V) (x : X) :
    change e T a (change e T b x) = change e T b (change e T a x) := by
  apply e.injective
  rw [change_eval,change_eval,change_eval,change_eval,h]

theorem change_inj {z : U} (i : Function.Injective (T.flip z)) :
    Function.Injective ((change e T).flip (e.symm z)) := by
  intro a b h
  apply i
  have k := congrArg e h
  rwa [LinearMap.flip_apply,LinearMap.flip_apply,change_eval,change_eval,e.apply_symm_apply] at k

namespace Chart
variable (d : Chart t)

def firstCode (e : X ≃ₗ[ℂ] third t) : X →ₗ[ℂ] Tensor 40 :=
  (LinearMap.applyₗ r.y).comp ((third t).subtype.comp e.toLinearMap)

variable (i : X ≃ₗ[ℂ] third t)
include d

theorem first_sur : LinearMap.range (firstCode i) = t.pool := by
  rw [← d.third_onto]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,(i x).property,rfl⟩
  rintro _ ⟨v,h,rfl⟩
  obtain ⟨x,k⟩ := i.surjective ⟨v,h⟩
  exact ⟨x,LinearMap.congr_fun (congrArg Subtype.val k) r.y⟩

theorem first_read (a : V) (x : X) :
    firstCode i (change i d.move a x) = (i x).val a := by
  change (i (change i d.move a x)).val r.y = _
  rw [change_eval,d.read]

theorem first_zero (x : X) (h : ∀ a, firstCode i (change i d.move a x) = 0) :
    x = 0 := by
  apply i.injective
  rw [map_zero]
  exact Subtype.ext (LinearMap.ext fun a => (d.first_read i a x).symm.trans (h a))

theorem first_swap (a b : V) (x : X) :
    firstCode i (change i d.move a x) b = firstCode i (change i d.move b x) a := by
  rw [d.first_read,d.first_read]
  exact (i x).property.2 a b

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.first_sur
#print axioms Rank41.Ten.Chart.first_swap
