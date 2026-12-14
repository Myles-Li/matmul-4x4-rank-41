import ExtraRestrictedSyn

/-! # The eighteen constrained products vanish before projecting the output -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s)

open Minor

theorem core_off (t : Trial r s) (el : Eligible (entries r.A) (entries r.N)) :
    p.core b ≤ LinearMap.ker ((atRow p.c).comp (r.panel b)) :=
  Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact p.base_zero t el b i)

theorem blend_off (t : Trial r s) (el : Eligible (entries r.A) (entries r.N)) :
    (blends (p.core b)).map (sumQuad (sample r b)) ≤ supportedOff s.rest := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,rfl⟩
  have z : vecMul p.c (r.panel b x) = 0 := p.core_off t el hx
  have a := p.controls t el (panel_cut x).1 (panel_cut x).2 z
  have v : sumQuad (sample r b) (blend x y) =
      (2 : ℂ) • (read r (r.panel b x) * read r (r.panel b y)) :=
    funext (fun i => sumQuad_blend _ _ _ _)
  rw [SetLike.mem_coe,Submodule.mem_comap,v]
  exact Submodule.smul_mem _ _ (s.product_off (Or.inl a))

theorem blend_null (t : Trial r s) (el : Eligible (entries r.A) (entries r.N))
    (m : B ∈ r.onPlane b) :
    (blends (p.core b)).map (screen r b s.restᶜ) ≤ LinearMap.ker (s.restrictedSyn B) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,rfl⟩
  have z : vecMul p.c (r.panel b x) = 0 := p.core_off t el hx
  have a := p.controls t el (panel_cut x).1 (panel_cut x).2 z
  have v : sumQuad (sample r b) (blend x y) =
      (2 : ℂ) • (read r (r.panel b x) * read r (r.panel b y)) :=
    funext (fun i => sumQuad_blend _ _ _ _)
  obtain ⟨u,w⟩ := s.H_row t.g.cov t.ready m y
  rw [SetLike.mem_coe,Submodule.mem_comap,LinearMap.mem_ker,screen,LinearMap.comp_apply,v,
    map_smul,map_smul,s.restricted_eq (s.product_off (Or.inl a)),
    s.exact_product t.g.cov m (r.panel_off t.g.cov b x) y (Or.inr a),
    r.panel_mul _ _ _ u,w,vecMulVec_zero,smul_zero]

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.blend_off
#print axioms Rank41.Extra.Face.blend_null
