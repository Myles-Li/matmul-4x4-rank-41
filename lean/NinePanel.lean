import NineTests

/-! # The physical image and kernel of a local word -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


namespace General
variable (g : General r s t)
include g

open Motion
variable {u v : localSpace r}

theorem panel_cut (x : T) : first r x ∈ Ten.cuts r (plane r) := by
  refine ⟨Ten.vanishOn_iff.mpr (fun v h => ?_),first_iff.mpr (g.allowed _)⟩
  rw [g.eq,add_mulVec,outer_apply,outer_apply,show axis0 r ⬝ᵥ v = 0 from h.1,
    show r.y ⬝ᵥ v = 0 from h.2,zero_smul,zero_smul,zero_add]

theorem core_slot (u : localSpace r) : model t u ∈ rim t :=
  ⟨⟨g.has_field _,model_zero _ _⟩,t.field_y _⟩

theorem in_region (u : localSpace r) (x : T) :
    blocks r.F (first r x) (model t u) ∈ sectionAt (region r) (perp r.y) := by
  refine ⟨g.realizes g.reg (g.core_slot u) _ (g.panel_cut x).2 (fun v => ?_),fun v => ?_⟩
  · rw [g.eq,vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec,map_add,map_smul,map_smul,
      model_zero,show model t u r.y = 0 from t.field_y _,smul_zero,smul_zero,add_zero]
  change r.y ⬝ᵥ (blocks r.F (first r x) (model t u) *ᵥ v) = 0
  rw [dotProduct_mulVec,blocks_row,show model t u r.y = 0 from t.field_y _,
    ← readAt_eq,map_zero,zero_dotProduct]

theorem weights (u : localSpace r) : LinearMap.range (weight r u) ≤
    (sectionAt (region r) (perp r.y)).map (Slc.record r.F r.i r.j) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,g.in_region u x,(g.block _ _).symm⟩

theorem at_most_six :
    finrank ℂ ((sectionAt (region r) (perp r.y)).map (Slc.record r.F r.i r.j)) ≤ 6 := by
  obtain ⟨a,b,_⟩ := g.envelope_spec g.reg
  have k := g.peak.section (perp_dim g.silent.1) b
  exact (Submodule.finrank_map_le _ _).trans (by omega)

theorem in_mask (u : localSpace r) {I : Masks} (o : I ⊆ Ten.Horizontal.mask r (word r u)) :
    LinearMap.range (weight r u) ≤
      (sectionAt (isolated r.F (horizontal r) I) (perp r.y)).map (Slc.record r.F r.i r.j) := by
  rintro _ ⟨x,rfl⟩
  have j := g.in_region u x
  refine ⟨_,⟨(isolated_iff _ _ _ _).mpr ⟨(g.envelope_spec g.reg).2.1 j.1,?_⟩,j.2⟩,
    (g.block u x).symm⟩
  intro i p
  obtain ⟨b,l⟩ := Ten.Horizontal.mask_iff.mp (o p)
  have z := congrFun (g.block u x).symm i
  change ev r.F r.i r.j (blocks r.F (first r x) (model t u)) i = weight r u x i at z
  rw [weight_eq] at z
  change ev r.F r.i r.j _ i = r.F.left i _ * word r u i at z
  rwa [ev,if_neg (fun a => l (r.ij_subset (by simpa using a))),b,mul_zero] at z

end General

end Rank41.Nine

#print axioms Rank41.Nine.General.panel_cut
#print axioms Rank41.Nine.General.weights
#print axioms Rank41.Nine.General.at_most_six
#print axioms Rank41.Nine.General.in_mask
