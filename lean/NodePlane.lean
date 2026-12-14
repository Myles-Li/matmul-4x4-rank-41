import SupportPlane
import NodeBound
import GraphSix

/-! # A common-row plane cannot be supported at an eigenvalue -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


abbrev BroadColumns := cols (entries r.A) ⊔ cols (entries r.N) = ⊤

theorem theta_ne (c : ℂ) : r.theta c ≠ 0 := sub_ne_zero.mpr (r.pure.independent c)

theorem blank_ratio (c : ℂ) : Blank r.F (r.groupAt c) (vecMulVec (r.theta c) r.y) := by
  intro i hi
  rw [theta,sub_vecMulVec,smul_vecMulVec,map_sub,map_smul,smul_eq_mul]
  rcases (Finset.mem_filter.mp hi).2 with t|t
  · rw [show r.F.left i (vecMulVec r.x r.y) = 0 from r.silent _ t,
      show r.F.left i (vecMulVec r.p r.y) = 0 from r.g.pure_respects r.pure i (r.silent _ t),
      mul_zero,sub_self]
  by_cases a : i ∈ r.I
  · rw [show r.F.left i (vecMulVec r.x r.y) = 0 from r.silent _ a,
      show r.F.left i (vecMulVec r.p r.y) = 0 from r.g.pure_respects r.pure i (r.silent _ a),
      mul_zero,sub_self]
  exact sub_eq_zero.mpr ((div_eq_iff (r.active_nonzero i a)).mp t)

theorem includes_anchors (c : ℂ) : r.I ⊆ r.groupAt c :=
  fun _ hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hi⟩

theorem moving_node (s : Smooth r.F r.y) (a : r.BroadColumns) (c : ℂ) :
    Moving r.F (r.groupAt c) (r.theta c) r.y := by
  refine ⟨r.g.toFrame.right_ne,s,r.blank_ratio c,?_⟩
  by_contra! bad
  have l {k : Fin n} (hk : k ∈ r.I) :
      cols (entries (r.F.left k)) ≤ perp (r.theta c) := by
    rintro _ ⟨w,rfl⟩
    change r.theta c ⬝ᵥ (entries (r.F.left k) *ᵥ w) = 0
    rw [← read_outer]
    exact (mask_zero _ _ _ _).mp (bad w) k (r.includes_anchors c hk)
  have m : (⊤ : Submodule ℂ V) ≤ perp (r.theta c) := a ▸
    (show cols (entries r.A) ⊔ cols (entries r.N) ≤ perp (r.theta c) from
      sup_le (l (r.ij_subset (by simp))) (l (r.ij_subset (by simp))))
  have t := Submodule.finrank_mono m
  rw [finrank_top,dimV,perp_dim (r.theta_ne c)] at t
  contradiction

def ThinNodes := ∀ (c : ℂ) (D : Submodule ℂ V), finrank ℂ D = 2 → ∀ v : V, v ≠ 0 →
  (∀ u ∈ D, vecMulVec u v ∈ r.nodes c) → False

theorem thin_nodes (s : Smooth r.F r.y) (o : Ordinary r.F r.y)
    (m : n ≤ 40) (two : r.I.card = 2) (a : r.BroadColumns ∨ 7 ≤ finrank ℂ r.pairSpace) :
    r.ThinNodes := by
  intro c D d v nv h
  rcases a with a|a
  · exact (r.moving_node s a c).no_plane r.correct m d nv h
  let L := (colOuter v).domRestrict D
  have b : LinearMap.range L ≤ r.nodes c := by
    rintro _ ⟨x,rfl⟩
    exact h _ x.property
  have j : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    exact Subtype.ext ((vecMulVec_eq_zero.mp e).resolve_right nv)
  have k := (Submodule.finrank_mono b).trans (r.node_bound m two o a _)
  rw [LinearMap.finrank_range_of_inj j,d] at k
  contradiction

end Rank41.Radial

#print axioms Rank41.Radial.thin_nodes
#print axioms Rank41.Radial.moving_node
