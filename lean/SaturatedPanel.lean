import FixedPanel
import TightEdges

/-! # Saturation in the vertical dimension estimate fixes the space of tests -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


structure Saturated : Prop where
  cov : r.Covered
  size : finrank ℂ r.J ≤ finrank ℂ r.E + 2 * finrank ℂ r.W

variable {r} (h : r.Saturated)
include h

theorem Saturated.equal :
    LinearMap.range r.edges = r.blind ∧ r.joined = r.imageJ := by
  have a := Submodule.finrank_mono r.edges_le
  have b := Submodule.finrank_mono (r.joined_le h.cov)
  have c := h.size
  rw [← dim_edges,← dim_joined,← dim_blind] at c
  exact ⟨Submodule.eq_of_le_of_finrank_le r.edges_le (by omega),
    Submodule.eq_of_le_of_finrank_le (r.joined_le h.cov) (by omega)⟩

theorem Saturated.blind {M : Mat4} (m : M ∈ r.J) (z : r.look M = 0) :
    M ∈ LinearMap.range r.edge := by
  have a : (⟨M,m⟩ : r.J) ∈ r.blind := z
  obtain ⟨w,e⟩ := h.equal.1.ge a
  exact ⟨w,congrArg Subtype.val e⟩

theorem Saturated.both {w : V} (m : w ∈ r.W) : (w,(0 : V)) ∈ r.E := by
  obtain ⟨u,t⟩ := h.blind (r.vertical_in_J h.cov m r.p) (r.look_p w)
  have y : vecMulVec r.p w = vecMulVec r.p u.val.1 - vecMulVec r.x u.val.2 := t.symm
  have a := congrArg (probe r.q) y
  rw [map_sub,probe_outer,probe_outer,probe_outer,r.pure.qx,zero_smul,sub_zero] at a
  have b : w = u.val.1 := smul_right_injective _ r.pure.qp a
  rw [b] at y ⊢
  have z := (vecMulVec_eq_zero.mp (sub_eq_self.mp y.symm)).resolve_left r.g.toFrame.left_ne
  rw [← z]
  exact u.property

theorem Saturated.observes {M : Mat4} (m : M ∈ r.J) :
    probe r.obs M ∈ r.W ∧ probe r.obsN M ∈ r.W :=
  show r.look M ∈ r.joined from h.equal.2.ge ⟨⟨M,m⟩,rfl⟩

theorem Saturated.frozen : r.firstPanel = fromMasks r.F r.spectrum := by
  apply r.invariant_panel
  intro C c
  apply (orthMat_iff _ _).mpr
  intro M m
  obtain ⟨a,b⟩ := h.observes m
  obtain ⟨l,q⟩ := r.lift_vertical h.cov a b
  have e := h.blind (r.J.sub_mem m l) (by rw [map_sub,q,sub_eq_zero]; rfl)
  have w := (orthMat_iff _ _).mp (r.test_panel h.cov c) _ e
  rw [map_sub,map_add,pairing_outer,pairing_outer,r.test_eval h.cov c (h.both a),
    r.test_eval h.cov c (h.both b),mulVec_zero,dotProduct_zero,dotProduct_zero,add_zero,
    sub_zero] at w
  exact w

end Rank41.Radial

#print axioms Rank41.Radial.Saturated.frozen
