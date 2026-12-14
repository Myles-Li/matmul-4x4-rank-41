import RowDifference
import NiceChart

/-! # Edges and the two vertical directions in the tight case -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil

theorem blind_edge (h : r.Tight) {M : Mat4} (m : M ∈ r.J) (z : r.look M = 0) :
    ∃ u v : V, (u,v) ∈ r.E ∧ M = vecMulVec r.p u - vecMulVec r.x v := by
  have k : (⟨M,m⟩ : r.J) ∈ r.blind := z
  rw [← (r.tight_equal h).1] at k
  obtain ⟨w,hw⟩ := k
  exact ⟨_,_,w.property,congrArg Subtype.val hw.symm⟩

theorem W_pair (h : r.Tight) {w : V} (m : w ∈ r.W) : (w,(0 : V)) ∈ r.E := by
  obtain ⟨u,v,e,t⟩ := r.blind_edge h (r.vertical_in_J h.cov m r.p) (r.look_p w)
  have a := congrArg (probe r.q) t
  rw [map_sub,probe_outer,probe_outer,probe_outer,r.pure.qx,zero_smul,sub_zero] at a
  have b : w = u := smul_right_injective _ r.pure.qp a
  subst u
  have g : vecMulVec r.x v = 0 := by
    exact sub_eq_self.mp t.symm
  have nv := (vecMulVec_eq_zero.mp g).resolve_left r.g.toFrame.left_ne
  exact nv ▸ e

theorem W_obs (h : r.Tight) {M : Mat4} (m : M ∈ r.J) :
    probe r.obs M ∈ r.W ∧ probe r.obsN M ∈ r.W := by
  have a : r.look M ∈ r.imageJ := ⟨⟨M,m⟩,rfl⟩
  rw [← (r.tight_equal h).2] at a
  exact a

theorem edge_form (h : r.Tight) {M : Mat4} (m : M ∈ r.J) :
    ∃ u v a b : V, (u,v) ∈ r.E ∧ a ∈ r.W ∧ b ∈ r.W ∧
      M = vecMulVec r.p u - vecMulVec r.x v + (vecMulVec r.d a + vecMulVec r.e b) := by
  obtain ⟨ma,mb⟩ := r.W_obs h m
  obtain ⟨l,q⟩ := r.lift_vertical h.cov ma mb
  obtain ⟨u,v,e,t⟩ := r.blind_edge h (r.J.sub_mem m l) (by rw [map_sub,q,sub_eq_zero]; rfl)
  exact ⟨u,v,_,_,e,ma,mb,sub_eq_iff_eq_add.mp t⟩

def theta (c : ℂ) := r.p - c • r.x

def Annihilates (c : ℂ) (z : V) := ∀ w ∈ r.delta c, w ⬝ᵥ z = 0

theorem edge_ann {c : ℂ} {z u v : V} (a : r.Annihilates c z) (e : (u,v) ∈ r.E) :
    v ⬝ᵥ z = c * (u ⬝ᵥ z) := by
  have t := a _ (r.in_delta c e)
  rwa [sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_eq_zero] at t

theorem J_test (h : r.Tight) {c : ℂ} {z : V} (a : r.Annihilates c z)
    {M : Mat4} (m : M ∈ r.J) : M *ᵥ z ∈ ray (r.theta c) := by
  obtain ⟨u,v,w,t,e,mw,mt,rfl⟩ := r.edge_form h m
  have aw := a w (r.W_le_delta c mw)
  have at' := a t (r.W_le_delta c mt)
  rw [add_mulVec,add_mulVec,sub_mulVec,outer_apply,outer_apply,outer_apply,outer_apply,
    aw,at',r.edge_ann a e,zero_smul,zero_smul,add_zero,add_zero]
  refine Submodule.mem_span_singleton.mpr ⟨u ⬝ᵥ z,?_⟩
  rw [theta,smul_sub,smul_smul,mul_comm]

end Rank41.Radial

#print axioms Rank41.Radial.W_pair
#print axioms Rank41.Radial.J_test
