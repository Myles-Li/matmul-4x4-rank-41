import RowRelations

/-! # Dimension estimates on the two projections of the output shift -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


abbrev obs := evalCol r.A r.y
abbrev observed := (probe r.obs).domRestrict r.J
abbrev D := V ⧸ LinearMap.range r.observed

theorem dim_D : finrank ℂ r.D + finrank ℂ (LinearMap.range r.observed) = 4 := by
  simpa [D,V,V4] using (LinearMap.range r.observed).finrank_quotient_add_finrank

theorem obs_ker {z t : V} (h : (z,t) ∈ r.E) :
    ∃ w : r.J, w ∈ LinearMap.ker r.observed ∧ probe r.q w = r.q r.p • z := by
  refine ⟨⟨_,r.from_E h⟩,?_,?_⟩
  · change probe r.obs (vecMulVec r.p z - vecMulVec r.x t) = 0
    rw [map_sub,probe_outer,probe_outer,show r.obs r.p = 0 from r.pure.ap,
      show r.obs r.x = 0 from r.g.ax,zero_smul,zero_smul,sub_zero]
  · change probe r.q (vecMulVec r.p z - vecMulVec r.x t) = _
    rw [map_sub,probe_outer,probe_outer,r.pure.qx,zero_smul,sub_zero]

def measure : r.J →ₗ[ℂ] V := (r.q r.p)⁻¹ • (probe r.q).domRestrict r.J

theorem surj_H {z : V} (h : z ∈ r.H) :
    ∃ w ∈ LinearMap.ker r.observed, r.measure w = z := by
  obtain ⟨t,ht⟩ := (r.H_mem z).mp h
  obtain ⟨w,hw,eq⟩ := r.obs_ker ht
  exact ⟨w,hw,by
    change (r.q r.p)⁻¹ • probe r.q w.val = z
    rw [eq,inv_smul_smul₀ r.pure.qp]⟩

theorem H_le_ker : finrank ℂ r.H ≤ finrank ℂ (LinearMap.ker r.observed) := by
  let L := r.measure.domRestrict (LinearMap.ker r.observed)
  have sub : r.H ≤ LinearMap.range L := by
    intro z hz
    obtain ⟨w,hw,eq⟩ := r.surj_H hz
    exact ⟨⟨w,hw⟩,eq⟩
  exact (Submodule.finrank_mono sub).trans L.finrank_range_le

theorem dim_H_D : 32 + r.I.card + finrank ℂ r.H ≤ n + finrank ℂ r.D := by
  have a := r.dim_D
  have b := r.dimJ
  have c := r.observed.finrank_range_add_finrank_ker
  have d := r.H_le_ker
  omega

theorem vertical_bound (cov : r.Covered) {t : V} (h : ((0 : V),t) ∈ r.E) (ht : t ≠ 0) :
    finrank ℂ r.H + 3 ≤ finrank ℂ r.J := by
  have sub : r.H ≤ LinearMap.range r.measure := by
    intro z hz
    obtain ⟨w,_,eq⟩ := r.surj_H hz
    exact ⟨w,eq⟩
  let lift := ((colOuter t).comp (LinearMap.ker r.q).subtype).codRestrict r.J
    (fun u => r.vertical_in_J cov h u)
  have inj : Function.Injective lift := by
    apply (injective_iff_map_eq_zero lift).mpr
    intro u eq
    have e : vecMulVec u.val t = 0 := congrArg Subtype.val eq
    exact Subtype.ext ((vecMulVec_eq_zero.mp e).resolve_right ht)
  have small : LinearMap.range lift ≤ LinearMap.ker r.measure := by
    rintro _ ⟨u,rfl⟩
    change (r.q r.p)⁻¹ • probe r.q (vecMulVec u.val t) = 0
    rw [probe_outer,show r.q u.val = 0 from u.property,zero_smul,smul_zero]
  have k := Submodule.finrank_mono small
  rw [LinearMap.finrank_range_of_inj inj] at k
  have a := r.q.finrank_range_add_finrank_ker
  have b := Submodule.finrank_le (LinearMap.range r.q)
  rw [finrank_self] at b
  have four : finrank ℂ V = 4 := by simp [V,V4]
  rw [four] at a
  have u := r.measure.finrank_range_add_finrank_ker
  have v := Submodule.finrank_mono sub
  omega

def Graph : Prop := ∀ t : V, ((0 : V),t) ∈ r.E → t = 0

theorem graph_of_dim (cov : r.Covered) (h : finrank ℂ r.J < finrank ℂ r.H + 3) : r.Graph := by
  intro t ht
  by_contra ne
  exact (not_le_of_gt h) (r.vertical_bound cov ht ne)

theorem Graph.unique {r : Radial n} (gr : r.Graph) {z t u : V}
    (a : (z,t) ∈ r.E) (b : (z,u) ∈ r.E) : t = u := by
  apply sub_eq_zero.mp
  apply gr
  have eq : (z,t) - (z,u) = ((0 : V), t-u) := by simp
  exact eq ▸ r.E.sub_mem a b

end Rank41.Radial

#print axioms Rank41.Radial.dim_H_D
#print axioms Rank41.Radial.vertical_bound
