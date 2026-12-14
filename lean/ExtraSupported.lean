import ExtraRelation

/-! # A relation gives a weighted vector on the exceptional set -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

theorem weighted_at (Q : Extn.Quad) (i : Fin 40) :
    weighted r b B Q i = word r B i * sumQuad (sample r b) Q i := by
  have u : sample r b i = (r.F.left i r.X)⁻¹ • reads r b i := rfl
  rw [weighted_apply,word_at,send_apply,sumQuad_apply,u,LinearMap.smul_apply,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  by_cases h : r.F.left i r.X = 0
  · rw [h,zero_mul,zero_mul,div_zero,zero_mul]
  field_simp

theorem supported_quad {Q : Extn.Quad} (m : Q ∈ outsideQuads s b) :
    weighted r b B Q ∈ within s.k := by
  intro i hi
  have ni : i ∉ s.block := mt (s.in_block i).mp hi
  rw [weighted_at]
  by_cases a : i ∈ r.I
  · rw [word_at,send_apply,r.silent _ a,zero_mul,zero_mul]
  have u : i ∈ s.restᶜ := Finset.mem_compl.mpr (fun h => (Finset.mem_union.mp h).elim a ni)
  rw [show sumQuad (sample r b) Q i = 0 from congrFun (LinearMap.mem_ker.mp m.2) ⟨i,u⟩,mul_zero]

theorem in_panel (Q : Extn.Quad) (h : Q ∈ panelSpace) : Q ∈ blends ⊤ :=
  (show panelSpace ≤ blends ⊤ from Submodule.span_le.mpr
    (by rintro _ ⟨p,rfl⟩; exact blend_mem Submodule.mem_top _)) h

theorem weighted_range (p : Point r s b) (m : B ∈ r.onPlane b) :
    ((outsideQuads s b).map (weighted r b B)).map (out r.F) ≤ LinearMap.range (s.K b) := by
  have k : blends ⊤ ≤ ((LinearMap.range (s.K b)).comap (out r.F)).comap (weighted r b B) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,_,y,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,Submodule.mem_comap,weighted_blend,map_smul]
    apply Submodule.smul_mem
    change heat r b B x y ∈ LinearMap.range (s.K b)
    rw [s.heat_value p.g p.ready m]
    exact Submodule.smul_mem _ _ ⟨_,rfl⟩
  exact Submodule.map_le_iff_le_comap.mpr (Submodule.map_le_iff_le_comap.mpr
    (fun Q h => k (in_panel Q h.1)))

end Rank41.Extra

#print axioms Rank41.Extra.weighted_range
#print axioms Rank41.Extra.supported_quad
