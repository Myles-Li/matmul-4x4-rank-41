import NineError

/-! # The spectral polynomial on the three-space -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}

namespace Eight
variable {K : End ℂ V}


variable {z v : V} {c : ℂ}

theorem Data.no_chain (g : Data r) (k : Partial r K) (hz : z ∈ ann r.W)
    (hv : v ∈ ann r.W) (nz : z ≠ 0) (a : K z = c • z)
    (e : K v - c • v = z) : False := by
  let A := r.onTest z
  let B := (r.onTest v).domRestrict (LinearMap.ker A)
  have top : LinearMap.range A ⊔ LinearMap.range B = ⊤ := by
    apply r.active_targets nz
    intro i hi
    obtain ⟨M,m,u⟩ := g.error k hi
    have x := u z hz
    rw [a,mulVec_smul,← sub_smul] at x
    by_cases h : r.ratio i = c
    · rw [h,sub_self,zero_smul] at x
      have t := u v hv
      rw [sub_eq_iff_eq_add.mp e,mulVec_add,mulVec_smul,h,← sub_sub,
        sub_right_comm,sub_self,zero_sub] at t
      apply Submodule.mem_sup_right
      exact neg_mem_iff.mp (show -(r.F.output i *ᵥ z) ∈ LinearMap.range B from
        ⟨⟨⟨M,m⟩,x⟩,t⟩)
    apply Submodule.mem_sup_left
    exact ((LinearMap.range A).smul_mem_iff (sub_ne_zero.mpr h)).mp ⟨⟨M,m⟩,x⟩
  have d := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.range B)
  rw [top,finrank_top,dimV] at d
  have u := g.chain_cost k hz hv a e
  rw [rank_pair] at u
  exact (show ∀ i j k : ℕ, 4+i=j+k → j+k≤3 → False by intros;omega) _ _ _ d u

theorem Data.root_off (g : Data r) (k : Partial r K) (hz : z ∈ ann r.W)
    (a : K z = c • z) (i : Fin 40) (hi : r.F.left i (vecMulVec (r.theta c) r.y) ≠ 0) :
    r.F.output i *ᵥ z ∈ LinearMap.range (r.onTest z) := by
  have nz : r.F.left i r.P - c * r.F.left i r.X ≠ 0 := by
    simpa only [P,X,theta,sub_vecMulVec,smul_vecMulVec,map_sub,map_smul,smul_eq_mul] using hi
  have nx : r.F.left i r.X ≠ 0 := by
    intro b
    exact nz (by rw [b,r.g.pure_respects r.pure i b,mul_zero,sub_zero])
  have ne : r.ratio i - c ≠ 0 := sub_ne_zero.mpr
    (fun t => nz (sub_eq_zero.mpr ((div_eq_iff nx).mp t)))
  obtain ⟨M,m,e⟩ := g.error k (i := i) (fun t => nx (r.silent _ t))
  apply ((LinearMap.range (r.onTest z)).smul_mem_iff ne).mp
  refine ⟨⟨M,m⟩,?_⟩
  change M *ᵥ z = _
  rw [e _ hz,a,mulVec_smul,sub_smul]

theorem Data.root_projection (g : Data r) (k : Partial r K) (hz : z ∈ ann r.W)
    (sm : Smooth r.F r.y) (a : K z = c • z) (nz : z ≠ 0) (w : V) :
    (r.A (vecMulVec (r.theta c) w), r.N (vecMulVec (r.theta c) w)) ∈
      LinearMap.range (((dotLeft z).prodMap (dotLeft z)).domRestrict r.imageJ) := by
  have h := sm.output r.correct ⟨r.v,r.yv⟩ nz _ (g.root_off k hz a) w
  obtain ⟨d,⟨⟨M,m⟩,hM⟩,ad⟩ := h
  change M *ᵥ z = d at hM
  have ax : r.A (vecMulVec (r.theta c) r.y) = 0 := by
    rw [theta,sub_vecMulVec,smul_vecMulVec,map_sub,map_smul,show r.A _ = 0 from r.pure.ap,
      show r.A _ = 0 from r.g.ax,smul_zero,sub_zero]
  have nx : r.N (vecMulVec (r.theta c) r.y) = 0 := by
    rw [theta,sub_vecMulVec,smul_vecMulVec,map_sub,map_smul,show r.N _ = 0 from r.pure.np,
      show r.N _ = 0 from r.g.nx,smul_zero,sub_zero]
  have q (f : V →ₗ[ℂ] ℂ) : z ⬝ᵥ probe f M = f d := by
    rw [← hM]
    have x : M *ᵥ z = ∑ j, z j • (fun i => M i j : V) := by
      funext i
      simp [mulVec,dotProduct,Finset.sum_apply,mul_comm]
    rw [x,map_sum]
    simp [dotProduct,probe]
  exact ⟨⟨_,⟨⟨M,m⟩,rfl⟩⟩,Prod.ext ((q r.obs).trans (ad r.i ax))
    ((q r.obsN).trans (ad r.j nx))⟩

theorem Data.root_formula (g : Data r) (k : Partial r K) (hz : z ∈ ann r.W)
    {u v : V} (d : Dual r.score r.scoreN u v) (a : K z = c • z) (nz : z ≠ 0) :
    (r.A (vecMulVec r.p u) - c) * (r.N (vecMulVec r.p v) - c) -
      r.N (vecMulVec r.p u) * r.A (vecMulVec r.p v) = 0 := by
  have t := low_det (g.project_cost hz)
    (g.root_projection k hz g.chosen.smooth a nz u) (g.root_projection k hz g.chosen.smooth a nz v)
  simpa only [theta,sub_vecMulVec,smul_vecMulVec,map_sub,map_smul,smul_eq_mul,
    show r.A (vecMulVec r.x u) = 1 from d.ad,show r.A (vecMulVec r.x v) = 0 from d.ae,
    show r.N (vecMulVec r.x u) = 0 from d.nd,show r.N (vecMulVec r.x v) = 1 from d.ne,
    mul_one,mul_zero,sub_zero] using t


end Eight
end Rank41.Nine

#print axioms Rank41.Nine.Eight.Data.no_chain
#print axioms Rank41.Nine.Eight.Data.root_formula
