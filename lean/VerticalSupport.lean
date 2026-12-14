import VerticalSubspace

/-! # Coefficients of invisible tensors have representatives on the flat labels -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

theorem supported {R : Mat4 →ₗ[ℂ] V} {w : Words 40} (a : Reads r v.z v.input R w)
    (z : ∀ M ∈ v.input, R M = 0) {i : Fin 40} (f : i ∉ v.flat) : w i = 0 := by
  have h := f
  rw [v.flat_iff] at h
  push Not at h
  obtain ⟨M,m,e⟩ := h
  have l := v.outside a f m
  rw [z _ m,vecMulVec_zero,map_zero] at l
  exact (mul_eq_zero.mp l).resolve_left e

theorem stack_class {Z : Tensor 40} {w : Words 40} (b : Carries r.F r.i r.j Z w)
    (c : ∀ i ∉ v.flat, w i = 0) {M : Mat4} (m : M ∈ firstSlot r) :
    Slc.project r.F r.i r.j (stack M Z) ∈ classes r v.flat := by
  have k : Twv.diag r.F M w ∈ native r v.flat := by
    apply (Rank41.off_iff _ _).mpr
    intro i h
    change r.F.left i M * w i = 0
    rcases Finset.mem_union.mp h with a|a
    · rw [c _ (Finset.mem_compl.mp a),mul_zero]
    have l := first_iff.mp m
    rw [t.cov _ l.1 l.2 i (r.silent _ a),zero_mul]
  refine ⟨_,k,?_⟩
  have z : Slc.project r.F r.i r.j (ev r.F r.i r.j (blocks r.F M Z)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  rw [b _ (first_iff.mp m),map_add,z,zero_add]

theorem pure_class {s : Datum 40} (h : rowTerm v.z s ∈ t.pool)
    (z : ∀ M ∈ v.input, Seven.decodeAt r s M = 0) (a : V) :
    Slc.project r.F r.i r.j (s.1 a) ∈ classes r v.flat := by
  obtain ⟨w,b⟩ := ((t.pool_iff _).mp h).1.2.2
  have k := v.stack_class b (fun _ f => v.supported (v.reads b) z f) (v.lift_mem a)
  rwa [stack_term,v.lift_at] at k

theorem base_class (p : d.Intact) {u : r.pairSpace} (h : u ∈ v.invisible) (a : V) :
    Slc.project r.F r.i r.j ((t.base u).1 a) ∈ classes r v.flat := by
  obtain ⟨g,z⟩ := v.invisible_iff.mp h
  obtain ⟨w,b⟩ := ((t.pool_iff _).mp (show v.mixed u ∈ t.pool from g)).1.2.2
  have k := v.stack_class b (fun _ f => v.supported (v.restriction p b) z f) (v.lift_mem a)
  change Slc.project _ _ _ (stack _ (rowTerm v.z (t.base u) + rowTerm (rowColumn t d.f u) v.s +
    rowTerm (rowColumn t d.j u) v.w)) ∈ _ at k
  rw [stack_add,stack_add,stack_term,stack_term,stack_term,v.lift_at,map_add,map_add] at k
  exact ((classes r v.flat).add_mem_iff_left (v.pure_class v.ps (fun _ m => (v.zero p m).1) _)).mp
    (((classes r v.flat).add_mem_iff_left (v.pure_class v.pw (fun _ m => (v.zero p m).2) _)).mp k)

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.base_class
