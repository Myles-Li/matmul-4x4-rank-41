import SevenModel
import SevenCommute
import SevenLayers

/-! # Realizing the net by commuting operators -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Net
variable (g : Net C y)

def projection (C : Submodule ℂ (End ℂ V)) (y : V) : cubic C →ₗ[ℂ] End ℂ V :=
  (LinearMap.applyₗ y).domRestrict (cubic C)

def conjugate (e : X ≃ₗ[ℂ] cubic C) : V →ₗ[ℂ] End ℂ X where
  toFun a := e.symm.toLinearMap.comp ((g.move a).comp e.toLinearMap)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    change e.symm (g.move (a+b) (e x)) = e.symm (g.move a (e x)) + e.symm (g.move b (e x))
    rw [map_add,LinearMap.add_apply,map_add]
  map_smul' c a := by
    apply LinearMap.ext
    intro x
    change e.symm (g.move (c • a) (e x)) = c • e.symm (g.move a (e x))
    rw [map_smul,LinearMap.smul_apply,map_smul]

theorem conjugate_eq (e : X ≃ₗ[ℂ] cubic C) (a : V) (x : X) :
    e (g.conjugate e a x) = g.move a (e x) := e.apply_symm_apply _

include g in
theorem realizes : Nonempty (Model C y) := by
  let : AddCommGroup (cubic C) := Module.addCommMonoidToAddCommGroup ℂ
  let e : X ≃ₗ[ℂ] cubic C := LinearEquiv.ofFinrankEq _ _ (dimX.trans g.eight.1.symm)
  obtain ⟨z,h,n⟩ := g.top_form
  refine ⟨⟨g,(projection C y).comp e.toLinearMap,g.conjugate e,e.symm z,
    fun u => n (congrArg Subtype.val (e.symm.injective (u.trans (map_zero e.symm).symm))),
    ?_,?_,?_,?_,?_,?_⟩⟩
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact (e x).property.1 _
    intro T m
    obtain ⟨f,hf,j⟩ := g.kernel_eq.2.ge m
    refine ⟨e.symm ⟨f,hf⟩,?_⟩
    change (e (e.symm ⟨f,hf⟩)).val y = T
    rw [e.apply_symm_apply]
    exact j
  · intro x
    apply e.injective
    rw [g.conjugate_eq,g.unit]
  · intro a b x
    apply e.injective
    simp only [g.conjugate_eq]
    exact g.commute _ _ _
  · intro a b x
    change (e (g.conjugate e a x)).val y b = (e (g.conjugate e b x)).val y a
    rw [g.conjugate_eq,g.conjugate_eq,g.read,g.read,(e x).property.2]
  · intro x k
    apply e.injective
    rw [map_zero]
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    have l : (e (g.conjugate e a x)).val y = 0 := k a
    rw [g.conjugate_eq,g.read] at l
    exact l
  change (e (e.symm z)).val y = 0
  rwa [e.apply_symm_apply]

end Net

end Rank41.Seven

#print axioms Rank41.Seven.Net.realizes
