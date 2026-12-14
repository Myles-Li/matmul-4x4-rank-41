import ExtraStage

/-! # The two coordinates of a surviving quadratic relation -/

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


theorem exists_different : ∃ i ∈ s.block, ∃ j ∈ s.block, q.slope i ≠ q.slope j := by
  by_contra! all
  obtain ⟨i,h⟩ : ∃ i, s.k i ≠ 0 := by by_contra! no; exact s.nonzero (funext no)
  have e : s.traceOn b q.x = q.slope i • s.k := by
    funext j
    rw [q.trace_at,Pi.smul_apply,smul_eq_mul]
    by_cases a : s.k j = 0
    · rw [a,mul_zero,mul_zero]
    exact congrArg (· * s.k j) (all _ ((s.in_block j).mpr a) _ ((s.in_block i).mpr h))
  apply q.hot
  exact (q.circ.kernel (b := b) q.x).mp (by
    rw [← s.trace_eq,e]; exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩)

theorem product_eq (Q : Extn.Quad) (p : Q ∈ panelSpace) :
    out r.F (weighted r b B Q) = q.channel (Q q.channel) • s.K b q.x.1 := by
  let L := (out r.F).comp (weighted r b B)
  let M := (q.channel.comp (LinearMap.applyₗ q.channel)).smulRight (s.K b q.x.1)
  suffices panelSpace ≤ LinearMap.ker (L - M) from sub_eq_zero.mp (this p)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let x := slot i.val.1
  let y := slot i.val.2
  apply LinearMap.mem_ker.mpr
  apply sub_eq_zero.mpr
  change out r.F (weighted r b B (blend x y)) = q.channel (blend x y q.channel) • s.K b q.x.1
  rw [weighted_blend,map_smul]
  change (2 : ℂ) • heat r b B x y = _
  rw [s.heat_value q.pt.g q.pt.ready q.m,q.reaction,blend_apply,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,mul_comm (q.channel y),← two_mul,smul_smul,smul_smul]
  rw [mul_assoc]

theorem modeled {Q : Extn.Quad} (p : Q ∈ outsideQuads s b) :
    ∃ a : ℂ, weighted r b B Q = a • s.k + q.channel (Q q.channel) • s.traceOn b q.x := by
  let v := q.channel (Q q.channel)
  have m := (within s.k).sub_mem (supported_quad (B := B) p)
    ((within s.k).smul_mem v (show s.traceOn b q.x ∈ _ by rw [s.trace_eq]; exact s.scaled _))
  have t := q.circ.unique m (by
    rw [map_sub,map_smul,q.product_eq Q p.1,s.trace_eq]
    change _ - v • r.decode (r.panel b q.x) s.k = 0
    rw [r.read_panel s.mem]; exact sub_self _)
  obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp t
  exact ⟨a,sub_eq_iff_eq_add.mp e.symm⟩

end Double

end Rank41.Extra

#print axioms Rank41.Extra.Double.modeled
#print axioms Rank41.Extra.Double.exists_different
