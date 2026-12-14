import ExtraBase

/-! # A second multiplier modulo the single extra line -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


namespace Point
variable {s : Split r} (p : Point r s b)
include p

theorem along (q : PeakAt r b) :
    ∀ᶠ t : ℂ in cofinite, ∃ v : active r, v ≠ 0 ∧
        ∀ x, tilt r b t x = 0 → panelMap r b v.val x ∈ r.thin b := by
  filter_upwards [projection_near q] with t ht
  have d := (initial_pair_count r b).trans ht
  rw [p.dim] at d
  obtain ⟨w,m,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show solutions r (r.y+t • b) b ≠ ⊥ from fun e => by rw [e,finrank_bot] at d; contradiction)
  obtain ⟨a,k⟩ := restored_thin w m
  refine ⟨⟨_,a⟩,?_,k⟩
  intro z
  have e : restore r w = 0 := congrArg Subtype.val z
  apply nw
  funext i
  by_cases hi : i ∈ r.I
  · obtain ⟨v,hv,rfl⟩ := m
    exact (model_iff.mp hv).1 i hi
  exact (mul_eq_zero.mp (show r.F.left i r.X * w i = 0 from congrFun e i)).resolve_left
    (r.active_nonzero _ hi)

theorem second (q : PeakAt r b) (four : Four r b) (m : B ∈ r.onPlane b) (nb : B ≠ 0) :
    ∃ v : active r, v ∉ line (direct r B) ∧
      ∀ x : T, x.1 = 0 → panelMap r b v.val x ∈ r.thin b ⊔ line s.k := by
  by_contra! bad
  let U := r.thin b ⊔ line s.k
  let F := testMod r b U
  have z : F (direct r B) = 0 := by
    apply LinearMap.ext
    intro x
    apply testMod_iff.mpr
    rw [direct_eq p.g]
    exact s.thin_sum p.g p.ready m ⟨_,rfl⟩
  have h (v : active r) (e : LinearMap.ker head ≤ LinearMap.ker (F v)) :
      v ∈ line (direct r B) := by
    by_contra ne
    obtain ⟨x,hx,j⟩ := bad v ne
    exact j (testMod_iff.mp (e (show x ∈ LinearMap.ker head from hx)))
  have u := stable F head (rho r b) (fun x => ⟨(x,0),rfl⟩) (direct_ne p.g nb) z h
  have follows : ∀ᶠ t : ℂ in cofinite,
      LinearMap.ker (tilt r b t) ≤ LinearMap.ker (s.coefficient b B) := by
    filter_upwards [u,p.along q] with t c a
    obtain ⟨v,nv,k⟩ := a
    have cv : v ∈ line (direct r B) := c v (fun x hx =>
      testMod_iff.mpr (Submodule.mem_sup_left (k x hx)))
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp cv
    have nd : d ≠ 0 := fun e => nv (by rw [e,zero_smul])
    intro x hx
    have j := k x hx
    rw [Submodule.coe_smul,map_smul,LinearMap.smul_apply,direct_eq p.g] at j
    exact s.kills _ (((r.thin b).smul_mem_iff nd).mp j).1
  obtain ⟨u₀,hu⟩ := follows.exists
  obtain ⟨t,ht,tu⟩ := (follows.and (eventually_cofinite_ne u₀)).exists
  obtain ⟨w,hw,wt,wu⟩ := (follows.and ((eventually_cofinite_ne t).and
    (eventually_cofinite_ne u₀))).exists
  exact s.needed p.g p.free m nb (four.three p.nrm.1 wt tu wu hw ht hu)

end Point

end Rank41.Extra

#print axioms Rank41.Extra.Point.second
