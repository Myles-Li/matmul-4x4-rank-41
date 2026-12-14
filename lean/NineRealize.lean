import NineAction

/-! # Realization of every tensor by a translate of one vector -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


attribute [local instance] layerGroup layerFinite

namespace Section
variable (d : Section r s t) (k : RegularAt r.F r.y)

include d k in
theorem model : Nonempty (Model t) := by
  obtain ⟨A,B,a,b,g,h⟩ := d.acts k
  let U := extendSpace ↥(layer t)
  let e : X ≃ₗ[ℂ] U := LinearEquiv.ofFinrankEq _ _ (by
    rw [dimX,show finrank ℂ U = _ from finrank_prod,d.layer_dim k,finrank_self])
  let J := e.symm.toLinearMap
  let P := (layer t).subtype.comp ((projY ↥(layer t)).comp e.toLinearMap)
  let z := start ↥(layer t)
  let F := (J.comp A).comp e.toLinearMap
  let G := (J.comp B).comp e.toLinearMap
  have l (x) : e (F x) = A (e x) := e.apply_symm_apply _
  have m (x) : e (G x) = B (e x) := e.apply_symm_apply _
  have v (x) : F (G x) = G (F x) := e.injective (by rw [l,m,m,l,h])
  have j (x) : P x = (e x).1.val := rfl
  refine ⟨⟨⟨⟨d.moves F G,d.moves_y F G,d.moves_comm F G v⟩,e.symm z,?_⟩,P,?_,?_,?_,?_⟩⟩
  · intro S p f
    have n := g (S.map e.toLinearMap) ⟨_,p,e.apply_symm_apply z⟩ (by
      rintro _ ⟨x,u,rfl⟩
      exact ⟨_,f s.d x u,by rw [d.moves_d];exact l _⟩) (by
      rintro _ ⟨x,u,rfl⟩
      exact ⟨_,f s.e x u,by rw [d.moves_e];exact m _⟩)
    apply top_unique
    intro x _
    obtain ⟨y,w,k⟩ := n.ge (show e x ∈ (⊤ : Submodule ℂ U) from Submodule.mem_top)
    exact e.injective k ▸ w
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact (e x).1.property
    intro T o
    exact ⟨e.symm (⟨T,o⟩,0),by rw [j,e.apply_symm_apply]⟩
  · rw [j,e.apply_symm_apply];rfl
  · intro q
    change e.symm z = 0 at q
    have n := e.apply_symm_apply z
    rw [q,map_zero] at n
    exact zero_ne_one (congrArg Prod.snd n)
  intro c x
  have u : P (F x) r.y = P x s.d := by rw [j,l,j];exact a _
  have w : P (G x) r.y = P x s.e := by rw [j,m,j];exact b _
  rw [d.shift,map_add,map_add,map_smul,map_smul,map_smul,LinearMap.add_apply,
    LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.smul_apply,u,w]
  exact (d.decompose (e x).1.property c).symm

end Section

end Rank41.Nine

#print axioms Rank41.Nine.Section.model
