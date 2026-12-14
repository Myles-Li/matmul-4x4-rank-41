import ExtraBlendNull

/-! # The remaining squares account for at most two output directions -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s)

open Minor

theorem surface_dim (t : Trial r s) (el : Eligible (entries r.A) (entries r.N))
    (l : LinearIndependent ℂ (squares r b)) :
    18 ≤ finrank ℂ ((blends (p.core b)).map (screen r b s.restᶜ)) := by
  have d := blends_size (p.core b)
  rw [p.core_four] at d
  have z : blends (p.core b) ⊓ LinearMap.ker (screen r b s.restᶜ) = ⊥ := by
    apply bot_unique
    rintro Q ⟨m,j⟩
    rw [← Minor.complete l]
    refine ⟨(show blends (p.core b) ≤ panelSpace from
      Submodule.span_le.mpr (by rintro _ ⟨x,_,y,rfl⟩; exact panel_mem _ _)) m,?_⟩
    have h := (Rank41.off_iff _ _).mp (p.blend_off t el ⟨_,m,rfl⟩)
    apply LinearMap.mem_ker.mpr
    funext i
    by_cases u : i ∈ s.rest
    · exact h i u
    exact congrFun (LinearMap.mem_ker.mp j) ⟨i,Finset.mem_compl.mpr u⟩
  have f := Twv.balance (blends (p.core b)) (screen r b s.restᶜ)
  rw [z,finrank_bot,add_zero] at f
  rw [f]
  omega

include p in
theorem two_dim (t : Trial r s) (el : Eligible (entries r.A) (entries r.N))
    (m : B ∈ r.onPlane b) (l : LinearIndependent ℂ (squares r b))
    (u : outsideQuads s b ≠ ⊥) :
    finrank ℂ ((panelSpace.map (screen r b s.restᶜ)).map (s.restrictedSyn B)) ≤ 2 := by
  let U := panelSpace.map (screen r b s.restᶜ)
  have cap : finrank ℂ U ≤ 20 := by
    have h := Twv.balance panelSpace (screen r b s.restᶜ)
    rw [panel_full] at h
    have v : 0 < finrank ℂ (outsideQuads s b) :=
      finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr u)
    exact (show ∀ x y : ℕ, x+y=21 → 0<y → x≤20 by intros; omega) _ _ h v
  have k : 18 ≤ finrank ℂ (U ⊓ LinearMap.ker (s.restrictedSyn B) : Submodule ℂ _) := by
    apply (p.surface_dim t el l).trans
    apply Submodule.finrank_mono
    exact le_inf (Submodule.map_mono
      (Submodule.span_le.mpr (by rintro _ ⟨x,_,y,rfl⟩; exact panel_mem _ _)))
      (p.blend_null t el m)
  have a := Twv.balance U (s.restrictedSyn B)
  exact (show ∀ x y z : ℕ, x+y=z → 18≤y → z≤20 → x≤2 by intros; omega) _ _ _ a k cap

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.two_dim
