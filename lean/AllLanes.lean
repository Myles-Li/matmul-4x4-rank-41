import LaneRank

/-! # Two compatible rows on every column are impossible -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


def laneColumns (p : V × V) : Submodule ℂ V :=
  LinearMap.ker ((send r.F r.X).comp (colOuter p.2) - (send r.F r.P).comp (colOuter p.1))

theorem laneColumns_iff {z : V} {p : V × V} : z ∈ r.laneColumns p ↔ p ∈ r.rowPairAt z :=
  LinearMap.mem_ker.trans sub_eq_zero

theorem inside_line {A : Mat4} {H : Submodule ℂ (V × V)} (high : 2 ≤ finrank ℂ H)
    {y : V} (openY : y ∈ cols A → cols A = ⊤)
    (L : H →ₗ[ℂ] V) (inj : Function.Injective L)
    (m : ∀ w, A *ᵥ L w ∈ ray y) (u : H) : A *ᵥ L u = 0 := by
  by_contra bad
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (m u)
  have ne : c ≠ 0 := by intro e; rw [e,zero_smul] at hc; exact bad hc.symm
  have top := openY (((cols A).smul_mem_iff ne).mp (hc.symm ▸ cols_mem A (L u)))
  have j := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.mulVecLin) rfl).mpr (LinearMap.range_eq_top.mp top)
  have sub : LinearMap.range (A.mulVecLin.comp L) ≤ ray y := by
    rintro _ ⟨w,rfl⟩
    exact m w
  have d := (Submodule.finrank_mono sub).trans (dim_ray _)
  rw [LinearMap.finrank_range_of_inj (f := A.mulVecLin.comp L) (fun _ _ e => inj (j e))] at d
  omega


theorem no_wide_lanes (o : r.OpenReads) {D : Submodule ℂ (V × V)}
    (h : 2 ≤ finrank ℂ D) (e : ∀ z ∈ perp r.y, D ≤ r.rowPairAt z) : False := by
  have pn : perp r.y ≠ ⊥ := by
    intro hb
    have d := perp_dim r.g.toFrame.right_ne
    rw [hb,finrank_bot] at d
    contradiction
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot pn
  let L (a : ℂ) := (LinearMap.snd ℂ V V - a • LinearMap.fst ℂ V V).domRestrict D
  have inj (a) : Function.Injective (L a) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    have ef : u.val.2 = a • u.val.1 := sub_eq_zero.mp hu
    have l := e z hz u.property
    have t := r.rowPairAt_iff.mp l
    rw [ef,vecMulVec_smul,map_smul] at t
    by_contra ne
    have n := r.first_component nz l (fun k => ne (Subtype.ext k))
    exact no_scalar r.correct r.g.detects r.pure.independent _ (vecMulVec_ne_zero nz n) a t.symm
  have act (k : Fin n) (hk : k ∉ r.I) (x : V) (w : D) :
      r.F.left k r.X * r.F.right k (vecMulVec x w.val.2) =
      r.F.left k r.P * r.F.right k (vecMulVec x w.val.1) ↔
      x ⬝ᵥ (entries (r.F.right k) *ᵥ L (r.ratio k) w) = 0 := by
    change _ ↔ x ⬝ᵥ (entries (r.F.right k) *ᵥ (w.val.2 - r.ratio k • w.val.1)) = 0
    rw [← read_outer,vecMulVec_sub,vecMulVec_smul,map_sub,map_smul,smul_eq_mul,sub_eq_zero]
    conv_rhs => rw [← mul_right_inj' (r.active_nonzero k hk),← mul_assoc,ratio,
      mul_div_cancel₀ _ (r.active_nonzero k hk)]
  have dn : D ≠ ⊥ := by intro n; rw [n,finrank_bot] at h; omega
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot dn
  have eq : w ∈ r.rowPairAt r.v := by
    apply r.rowPairAt_iff.mpr
    funext k
    by_cases i : k ∈ r.I
    · rw [send_apply,send_apply,r.g.pure_respects r.pure k (r.silent _ i),r.silent _ i,
        zero_mul,zero_mul]
    apply (act k i _ ⟨w,hw⟩).mpr
    rw [inside_line h (o k) _ (inj (r.ratio k)) ?_ ⟨w,hw⟩,dotProduct_zero]
    intro u
    apply annihilator_ray
    intro x b
    exact (act k i x u).mp (congrFun (r.rowPairAt_iff.mp (e x b u.property)) k)
  have a := (r.pair_rows (r.rowPairAt_iff.mp eq)).1
  rw [vecMul_vecMulVec,r.yv,one_smul] at a
  exact r.first_component nz (e z hz hw) nw a

end Rank41.Radial

#print axioms Rank41.Radial.no_wide_lanes
