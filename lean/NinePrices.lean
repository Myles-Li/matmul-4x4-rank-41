import NinePartial

/-! # Only one dimension remains after the two vertical directions -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}

namespace Eight
variable {K : End ℂ V}


namespace Data
variable (g : Data r)
include g

theorem cost {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (L : r.J →ₗ[ℂ] X) (u : ∀ a b : V, ∀ h : vecMulVec r.d a + vecMulVec r.e b ∈ r.J,
      a ∈ r.W → b ∈ r.W → L ⟨_,h⟩ = 0) :
    rk L ≤ 1 + rk (L.comp r.edges) := by
  let f := r.look.domRestrict r.J
  have l : r.joined ≤ (LinearMap.ker L).map f := by
    rintro ⟨a,b⟩ m
    obtain ⟨h,e⟩ := r.lift_vertical g.chosen.strong.cov m.1 m.2
    exact ⟨⟨_,h⟩,u _ _ _ m.1 m.2,e⟩
  have b := Submodule.finrank_mono l
  rw [r.dim_joined,g.vertical] at b
  have a : (LinearMap.ker f).map L ≤ LinearMap.range (L.comp r.edges) := by
    rintro _ ⟨x,p,rfl⟩
    obtain ⟨v,rfl⟩ := g.blind.ge p
    exact ⟨v,rfl⟩
  have s := Seven.switch_rank ⊤ L f
  rw [Submodule.map_top,top_inf_eq,Submodule.map_top,top_inf_eq] at s
  have d : finrank ℂ (LinearMap.range f) = 3 := g.watches
  exact (show ∀ i j k n v : ℕ, i+j=k+n → 2≤j → k=3 → n≤v → i≤1+v by
    intros;omega) _ _ _ _ _ s b d (Submodule.finrank_mono a)

theorem project_cost {z : V} (m : z ∈ ann r.W) :
    finrank ℂ (LinearMap.range (((dotLeft z).prodMap (dotLeft z)).domRestrict r.imageJ)) ≤ 1 := by
  let L := ((dotLeft z).prodMap (dotLeft z)).domRestrict r.imageJ
  have l : r.joined ≤ (LinearMap.ker L).map r.imageJ.subtype := by
    rintro ⟨a,b⟩ p
    exact ⟨⟨_,r.joined_le g.chosen.strong.cov p⟩,
      Prod.ext (ann_iff.mp m a p.1) (ann_iff.mp m b p.2),rfl⟩
  have a := Submodule.finrank_mono l
  rw [r.dim_joined,g.vertical,Submodule.finrank_map_subtype_eq] at a
  have e := L.finrank_range_add_finrank_ker
  rw [g.watches] at e
  exact (show ∀ a b : ℕ, a+b=3 → 2≤b → a≤1 by intros;omega) _ _ e a

end Data

end Eight
end Rank41.Nine

#print axioms Rank41.Nine.Eight.Data.cost
#print axioms Rank41.Nine.Eight.Data.project_cost
