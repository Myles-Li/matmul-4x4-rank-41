import NoJordan
import SmoothColumns

/-! # A quadratic condition on the eigenvalues of the row operator -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil

variable {K : End ℂ V} {z : V} {c : ℂ}

theorem root_off (g : r.Covered) (full : r.H = ⊤) (k : r.RowAction K)
    (a : K z = c • z) (i : Fin n) (hi : r.F.left i (vecMulVec (r.theta c) r.y) ≠ 0) :
    r.F.output i *ᵥ z ∈ LinearMap.range (r.onTest z) := by
  have nz : r.F.left i r.P - c * r.F.left i r.X ≠ 0 := by
    simpa only [P,X,theta,sub_vecMulVec,smul_vecMulVec,map_sub,map_smul,smul_eq_mul] using hi
  have nx : r.F.left i r.X ≠ 0 := by
    intro b
    exact nz (by rw [b,r.g.pure_respects r.pure i b,mul_zero,sub_zero])
  have ne : r.ratio i - c ≠ 0 := sub_ne_zero.mpr
    (fun t => nz (sub_eq_zero.mpr ((div_eq_iff nx).mp t)))
  obtain ⟨M,m,e⟩ := r.action_error g full k (i := i) (fun t => nx (r.silent _ t))
  apply ((LinearMap.range (r.onTest z)).smul_mem_iff ne).mp
  refine ⟨⟨M,m⟩,?_⟩
  change M *ᵥ z = _
  rw [e,a,mulVec_smul,sub_smul]

theorem root_projection (g : r.Covered) (full : r.H = ⊤) (k : r.RowAction K)
    (sm : Smooth r.F r.y) (a : K z = c • z) (nz : z ≠ 0) (w : V) :
    (r.A (vecMulVec (r.theta c) w), r.N (vecMulVec (r.theta c) w)) ∈
      LinearMap.range (((dotLeft z).prodMap (dotLeft z)).domRestrict r.imageJ) := by
  have h := sm.output r.correct ⟨r.v,r.yv⟩ nz _ (r.root_off g full k a) w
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

theorem low_det {D : Submodule ℂ (ℂ × ℂ)} (d : finrank ℂ D ≤ 1)
    {a b c f : ℂ} (m : (a,b) ∈ D) (k : (c,f) ∈ D) : a*f - b*c = 0 := by
  by_cases z : (a,b) = (0,0)
  · rw [(Prod.mk.inj z).1,(Prod.mk.inj z).2,zero_mul,zero_mul,sub_self]
  have e := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
    (d.trans (finrank_span_singleton (show (a,b) ≠ (0 : ℂ × ℂ) from z)).ge)
  obtain ⟨t,p⟩ := Submodule.mem_span_singleton.mp (e.ge k)
  have u : t * a = c := congrArg Prod.fst p
  have v : t * b = f := congrArg Prod.snd p
  rw [← u,← v]
  ring

theorem root_formula (g : r.Covered) (full : r.H = ⊤) (k : r.RowAction K)
    (sm : Smooth r.F r.y) (j : finrank ℂ r.J ≤ finrank ℂ r.E + 1)
    {u v : V} (d : Dual r.score r.scoreN u v) (a : K z = c • z) (nz : z ≠ 0) :
    (r.A (vecMulVec r.p u) - c) * (r.N (vecMulVec r.p v) - c) -
      r.N (vecMulVec r.p u) * r.A (vecMulVec r.p v) = 0 := by
  have l : finrank ℂ r.imageJ ≤ 1 := by
    have b := r.dim_blind
    have m := Submodule.finrank_mono r.edges_le
    rw [r.dim_edges] at m
    omega
  have t := low_det (LinearMap.finrank_range_le _ |>.trans l)
    (r.root_projection g full k sm a nz u) (r.root_projection g full k sm a nz v)
  simpa only [theta,sub_vecMulVec,smul_vecMulVec,map_sub,map_smul,smul_eq_mul,
    show r.A (vecMulVec r.x u) = 1 from d.ad,show r.A (vecMulVec r.x v) = 0 from d.ae,
    show r.N (vecMulVec r.x u) = 0 from d.nd,show r.N (vecMulVec r.x v) = 1 from d.ne,
    mul_one,mul_zero,sub_zero] using t

end Rank41.Radial

#print axioms Rank41.Radial.root_formula
