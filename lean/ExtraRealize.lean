import ExtraModel

/-! # Both coefficient values are realized, forcing visibility of the entire block -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

namespace Double
variable (q : Double s b B)
include q


theorem realize (a d : ℂ) : ∃ Q ∈ outsideQuads s b,
    q.channel (Q q.channel) = d ∧
      ∀ i : Fin 40, word r B i * sumQuad (sample r b) Q i = (a + d*q.slope i)*s.k i := by
  let W := (outsideQuads s b).map (weighted r b B)
  let U := Extn.line s.k ⊔ Extn.line (s.traceOn b q.x)
  have l : W ≤ U := by
    rintro _ ⟨Q,h,rfl⟩
    obtain ⟨c,e⟩ := q.modeled h
    rw [e]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨c,rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)
  have m : finrank ℂ U ≤ 2 := ((Extn.line s.k).finrank_add_le_finrank_add_finrank _).trans
    (Nat.add_le_add (line_le _) (line_le _))
  have n : finrank ℂ W = 2 := (q.pt.faithful_weight q.m q.nb).trans q.dim
  have y : W = U := Submodule.eq_of_le_of_finrank_le l (m.trans n.ge)
  have h : a • s.k + d • s.traceOn b q.x ∈ W := y.ge
    (Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨a,rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨d,rfl⟩))
  obtain ⟨Q,p,e⟩ := h
  refine ⟨Q,p,?_,?_⟩
  · have j := q.product_eq Q p.1
    rw [e,map_add,map_smul,map_smul,((r.memS _).mp s.mem.1).1,smul_zero,zero_add,s.trace_eq,
      show out r.F (r.scale (r.panel b q.x) s.k) = s.K b q.x.1 from r.read_panel s.mem b q.x] at j
    exact smul_left_injective ℂ q.hot j.symm
  intro i
  rw [← weighted_at,e,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,q.trace_at,
    smul_eq_mul,smul_eq_mul,← mul_assoc,← add_mul]
  rfl

theorem seen (i : Fin 40) (m : i ∈ s.block) : word r B i ≠ 0 := by
  obtain ⟨Q,_,_,k⟩ := q.realize 1 0
  intro z
  have h := k i
  rw [z,zero_mul,zero_mul,add_zero,one_mul] at h
  exact (s.in_block i).mp m h.symm

end Double

end Rank41.Extra

#print axioms Rank41.Extra.Double.realize
#print axioms Rank41.Extra.Double.seen
