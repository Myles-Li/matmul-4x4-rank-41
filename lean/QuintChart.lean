import PlainExclusion

/-! # The common row plane in the five-dimensional case -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}


structure Case (r s : Radial 40) : Prop extends r.FinalChart s where
  simult : finrank ℂ r.simult = 12
  five : finrank ℂ r.E = 5
  three : finrank ℂ r.H = 3
  pairs : finrank ℂ r.pairSpace = finrank ℂ r.E
  equality : finrank ℂ r.G = finrank ℂ r.Q
  actual : r.actualRows = ⊤

namespace Case
variable (a : Case r s)
include a

theorem counts :
    finrank ℂ r.W = 2 ∧ finrank ℂ r.J = 10 ∧ finrank ℂ r.Q = 3 ∧
    finrank ℂ r.G = 3 ∧ finrank ℂ r.firstPanel = 6 := by
  have k := a.chosen.limits
  have j := k.da
  have q := k.dc
  have p := k.de
  have h : finrank ℂ r.J + finrank ℂ r.firstPanel = 16 := orthMat_dim _
  rw [a.simult] at j
  rw [a.pairs,a.five] at q
  rw [a.three,a.five] at p
  rw [a.equality]
  omega

theorem exact_edges : LinearMap.range r.edges = r.blind := by
  have j := a.counts
  have h := r.imageJ.finrank_quotient_add_finrank
  rw [finrank_prod,dimV] at h
  change finrank ℂ r.G + _ = _ at h
  have d := r.dim_blind
  apply Submodule.eq_of_le_of_finrank_le r.edges_le
  rw [r.dim_edges,a.five]
  omega

theorem horizontal {w : V} (m : w ∈ r.W) : (w,(0 : V)) ∈ r.E := by
  have z : (⟨_,r.vertical_in_J a.front.cov m r.p⟩ : r.J) ∈ r.blind := r.look_p w
  obtain ⟨⟨⟨u,v⟩,t⟩,j⟩ := a.exact_edges.ge z
  have k : vecMulVec r.p w = vecMulVec r.p u - vecMulVec r.x v := congrArg Subtype.val j.symm
  have l := congrArg (probe r.q) k
  rw [map_sub,probe_outer,probe_outer,probe_outer,r.pure.qx,zero_smul,sub_zero] at l
  have b : w = u := smul_right_injective _ r.pure.qp l
  subst u
  have g : vecMulVec r.x v = 0 := sub_eq_self.mp k.symm
  exact ((vecMulVec_eq_zero.mp g).resolve_left r.g.toFrame.left_ne) ▸ t

theorem sub : r.W ≤ r.H := fun w m => (r.H_mem w).mpr ⟨0,a.horizontal m⟩

theorem rows {C : Mat4} (m : C ∈ r.firstPanel) {w : V} (h : w ∈ r.W) :
    C *ᵥ w = 0 ∧ r.nextTest C *ᵥ w = 0 := by
  have u := r.test_eval a.front.cov m (r.mem_W.mp h)
  have v := r.test_eval a.front.cov m (a.horizontal h)
  exact ⟨u.symm.trans (mulVec_zero _),v.trans (mulVec_zero _)⟩

end Case

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.horizontal
#print axioms Rank41.Radial.Quint.Case.rows
