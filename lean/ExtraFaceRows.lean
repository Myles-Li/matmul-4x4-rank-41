import ExtraFacePivot

/-! # Four panel directions land in the kernel of the missing output row -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s)

theorem vanishing (t : Trial r s) (e : Eligible (entries r.A) (entries r.N))
    (m : B ∈ r.onPlane b) (f : FreeRow r.y b) {x : T} (h : vecMul p.c (r.panel b x) = 0) :
    s.coefficient b B x = 0 := by
  obtain ⟨u,a⟩ := normalized_dot p.nc
  have v := p.trace_zero t e h
  have z : s.K b x.1 = 0 := (t.circuit.kernel (b := b) x).mp
    (by rw [← s.trace_eq,v]; exact Submodule.zero_mem _)
  have k := s.tied t.g.cov t.ready m (u,0,0) x
  rw [z,smul_zero] at k
  exact (smul_eq_zero.mp k).resolve_right (p.pulse t f u a)

theorem group_silent (t : Trial r s) (e : Eligible (entries r.A) (entries r.N))
    (m : B ∈ r.onPlane b) (f : FreeRow r.y b) {x : T} (h : vecMul p.c (r.panel b x) = 0)
    (i : Fin 40) (k : i ∈ s.block) : r.F.right i (s.H b B x) = 0 := by
  have l := s.H_eq t.g.cov m x
  rw [p.vanishing t e m f h,zero_smul,add_zero] at l
  have a := congrFun l i
  have z : x ∈ LinearMap.ker (s.traceOn b) := p.trace_zero t e h
  rw [shot_apply,send_apply,send_apply,s.vanish t.g.cov z i (Finset.mem_union_right _ k),
    zero_mul] at a
  exact (mul_eq_zero.mp a).resolve_left (r.active_nonzero _ (Finset.disjoint_right.mp s.active_block k))

theorem narrow (t : Trial r s) (e : Eligible (entries r.A) (entries r.N))
    (m : B ∈ r.onPlane b) (f : FreeRow r.y b) {x : T} (h : vecMul p.c (r.panel b x) = 0) :
    s.H b B x *ᵥ p.v = 0 := by
  apply dot_tests
  intro w
  obtain ⟨M,j⟩ := r.eligible_slice e p.nc w
  have a : r.adjust M * s.H b B x ∈ s.remaining := by
    have k : send r.F (r.adjust M) (s.H b B x) ∈ supportedOff s.rest := by
      apply (Rank41.off_iff _ _).mpr
      intro i hi
      rw [send_apply]
      rcases Finset.mem_union.mp hi with u|u
      · rw [t.g.cov _ (r.adjust_A M) (r.adjust_N M) _ (r.silent _ u),zero_mul]
      rw [p.group_silent t e m f h _ u,mul_zero]
    exact ⟨⟨_,k⟩,recover r.F r.correct _ _⟩
  have l := p.cut _ a
  rwa [← mulVec_mulVec,dotProduct_mulVec,show vecMul p.c (r.adjust M) = w from j] at l

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.narrow
