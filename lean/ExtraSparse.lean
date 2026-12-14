import ExtraRadial

/-! # A nonzero difference supported on a proper set of panel readings -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


namespace Point
variable {s : Split r} (p : Point r s b)
include p

theorem tied_zero (m : B ∈ r.onPlane b) (nb : B ≠ 0) :
    ∀ x : T, s.coefficient b B x = 0 → s.K b x.1 = 0 := by
  obtain ⟨M,e⟩ := (s.tied p.g p.ready m).outer (s.needed p.g p.free m nb)
  intro x hx
  rw [e,hx,zero_smul]

theorem compare (m : B ∈ r.onPlane b) (nb : B ≠ 0)
    {v : Words n} (a : s.Admits b v) :
    ∃ (t : ℂ) (x : T), x ≠ 0 ∧ panelMap r b v x = t • r.shot b B x := by
  by_contra! none
  have f : LinearPencil.Free (r.shot b B) (panelMap r b v) := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      exact fun _ h => r.faithful p.nrm (r.pair_le B.property) (fun e => nb (Subtype.ext e)) h
    · apply (injective_iff_map_eq_zero _).mpr
      intro x h
      exact by_contradiction fun nx => none 0 x nx (by rw [h,zero_smul])
    exact fun t x h => by_contradiction fun nx => none t x nx h
  rw [← diagonal_shot r b B] at f
  have z := s.needed p.g p.free m nb
  let l := s.coefficient b B
  obtain ⟨u,hu⟩ : ∃ u, l u = 1 := by
    obtain ⟨y,ny⟩ : ∃ y, l y ≠ 0 := by by_contra! h; exact z (LinearMap.ext h)
    exact ⟨(l y)⁻¹ • y,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ny]⟩
  let W := line (panelMap r b v u)
  have k : LinearMap.range (panelMap r b v) ≤ s.packet b ⊔ W := by
    rintro _ ⟨x,rfl⟩
    have t := a.high p.g l (p.tied_zero m nb) (x := x-l x • u)
      (by rw [map_sub,map_smul,hu,smul_eq_mul,mul_one,sub_self])
    rw [map_sub,map_smul] at t
    exact Submodule.mem_sup.mpr ⟨_,t,_,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,
      sub_add_cancel _ _⟩
  have d : finrank ℂ (s.packet b) ≤ 8 + 1 :=
    ((r.thin b).finrank_add_le_finrank_add_finrank _).trans
      (Nat.add_le_add (r.dim_thin p.nrm.1).le (line_le _))
  apply conflict f (p.local_zero m nb) (D := s.packet b ⊔ W)
  · rw [diagonal_shot]
    exact sup_le ((s.thin_sum p.g p.ready m).trans le_sup_left) k
  exact ((s.packet b).finrank_add_le_finrank_add_finrank _).trans (Nat.add_le_add d (line_le _))

theorem sparse (q : PeakAt r b) (four : Four r b) (m : B ∈ r.onPlane b) (nb : B ≠ 0) :
    ∃ v : active r, v ≠ 0 ∧ s.Admits b v.val ∧ ∃ x : T, x ≠ 0 ∧ panelMap r b v.val x = 0 := by
  obtain ⟨v,nv,av⟩ := p.second q four m nb
  obtain ⟨c,x,nx,e⟩ := p.compare m nb av
  refine ⟨v - c • direct r B,?_,?_,x,nx,?_⟩
  · exact fun h => nv (Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp h).symm⟩)
  · intro y hy
    rw [Submodule.coe_sub,Submodule.coe_smul,map_sub,map_smul,LinearMap.sub_apply,
      LinearMap.smul_apply,direct_eq p.g]
    exact (s.packet b).sub_mem (av _ hy) ((s.packet b).smul_mem c
      (s.thin_sum p.g p.ready m ⟨_,rfl⟩))
  rw [Submodule.coe_sub,Submodule.coe_smul,map_sub,map_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,direct_eq p.g,e,sub_self]

end Point

end Rank41.Extra

#print axioms Rank41.Extra.Point.sparse
