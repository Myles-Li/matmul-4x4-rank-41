import NinePencil

/-! # The dual row action on a three-space -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}

namespace Eight
variable {K : End ℂ V}


structure Data (r : Radial 40) : Prop where
  chosen : r.Selected
  size : finrank ℂ r.pairSpace = 8
  full : r.H = ⊤
  rows : finrank ℂ r.E = 5
  vertical : finrank ℂ r.W = 1
  budget : finrank ℂ r.J = 8
  watches : finrank ℂ r.imageJ = 3

def Partial (r : Radial 40) (K : End ℂ V) :=
  ∀ u v : V, (u,v) ∈ r.E → ∀ z ∈ ann r.W, v ⬝ᵥ z = u ⬝ᵥ K z

namespace Data
variable (g : Data r)
include g

theorem blind : LinearMap.range r.edges = r.blind := by
  have e := r.dim_blind
  rw [g.watches,g.budget] at e
  exact Submodule.eq_of_le_of_finrank_le r.edges_le (by rw [r.dim_edges,g.rows];omega)

theorem both {w : V} (h : w ∈ r.W) : (w,(0 : V)) ∈ r.E := by
  have a := r.vertical_in_J g.chosen.strong.cov h r.p
  have l : (⟨_,a⟩ : r.J) ∈ r.blind := r.look_p w
  obtain ⟨u,q⟩ := g.blind.ge l
  have b : vecMulVec r.p w = vecMulVec r.p u.val.1 - vecMulVec r.x u.val.2 :=
    congrArg Subtype.val q.symm
  have y := congrArg (probe r.q) b
  rw [map_sub,probe_outer,probe_outer,probe_outer,r.pure.qx,zero_smul,sub_zero] at y
  have e : w = u.val.1 := smul_right_injective _ r.pure.qp y
  rw [e] at b ⊢
  have z := (vecMulVec_eq_zero.mp (sub_eq_self.mp b.symm)).resolve_left r.g.toFrame.left_ne
  rw [← z];exact u.property

theorem action : ∃ K, Partial r K := by
  let π := (LinearMap.fst ℂ V V).domRestrict r.E
  have su : Function.Surjective π := by
    intro v
    obtain ⟨w,h⟩ := (r.H_mem _).mp (show v ∈ r.H from g.full.ge trivial)
    exact ⟨⟨_,h⟩,rfl⟩
  obtain ⟨σ,e⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr su)
  let A := (LinearMap.snd ℂ V V).comp (r.E.subtype.comp σ)
  refine ⟨(LinearMap.toMatrix' A).transpose.mulVecLin,fun u v p z k => ?_⟩
  change v ⬝ᵥ z = u ⬝ᵥ (LinearMap.toMatrix' A).transpose *ᵥ z
  rw [dotProduct_mulVec,vecMul_transpose,LinearMap.toMatrix'_mulVec]
  have q : (u,A u) ∈ r.E := by
    have i : (σ u).val.1 = u := LinearMap.congr_fun e _
    exact (show (u,A u) = (σ u).val from Prod.ext i.symm rfl).symm ▸ (σ u).property
  have b : v - A u ∈ r.W := r.mem_W.mpr (by
    simpa only [Prod.mk_sub_mk,sub_self] using r.E.sub_mem p q)
  exact sub_eq_zero.mp (by rw [← sub_dotProduct,dotProduct_comm];exact ann_iff.mp k _ b)

theorem stable (a : Partial r K) {z : V} (l : z ∈ ann r.W) : K z ∈ ann r.W :=
  ann_iff.mpr fun w m => by rw [dotProduct_comm,← a _ _ (g.both m) _ l,zero_dotProduct]

end Data

end Eight
end Rank41.Nine

#print axioms Rank41.Nine.Eight.Data.blind
#print axioms Rank41.Nine.Eight.Data.action
#print axioms Rank41.Nine.Eight.Data.stable
