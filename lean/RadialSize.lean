import RadialDimensions

/-! # Paired row dimensions and the output space -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


def edge : r.E →ₗ[ℂ] M4 ℂ :=
  ((rowOuter r.p).comp (LinearMap.fst ℂ V V) -
    (rowOuter r.x).comp (LinearMap.snd ℂ V V)).comp r.E.subtype

theorem edge_inj : Function.Injective r.edge := by
  apply (injective_iff_map_eq_zero r.edge).mpr
  rintro ⟨⟨u,v⟩,_⟩ e
  change vecMulVec r.p u - vecMulVec r.x v = 0 at e
  have h := congrArg (probe r.q) (sub_eq_zero.mp e)
  rw [probe_outer,probe_outer,r.pure.qx,zero_smul] at h
  have hu : u = 0 := (smul_eq_zero.mp h).resolve_left r.pure.qp
  subst u
  rw [vecMulVec_zero,zero_sub,neg_eq_zero] at e
  have hv := (vecMulVec_eq_zero.mp e).resolve_left r.g.toFrame.left_ne
  exact Subtype.ext (Prod.ext rfl hv)

theorem dim_E_D : 4 + finrank ℂ r.E ≤ finrank ℂ r.J + finrank ℂ r.D := by
  let L := r.edge.codRestrict r.J (fun z => r.from_E z.property)
  have inj : Function.Injective L := fun _ _ eq => r.edge_inj (congrArg Subtype.val eq)
  have le : LinearMap.range L ≤ LinearMap.ker r.observed := by
    rintro _ ⟨z,rfl⟩
    change probe r.obs (vecMulVec r.p z.val.1 - vecMulVec r.x z.val.2) = 0
    rw [map_sub,probe_outer,probe_outer,show r.obs r.p = 0 from r.pure.ap,
      show r.obs r.x = 0 from r.g.ax,zero_smul,zero_smul,sub_zero]
  have a := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj inj] at a
  have u := r.dim_D
  have v := r.observed.finrank_range_add_finrank_ker
  omega

theorem dim_E_J : finrank ℂ r.E ≤ finrank ℂ r.J := by
  have a := r.dim_E_D
  have b := r.dim_D
  omega

abbrev toFirst := (LinearMap.fst ℂ V V).domRestrict r.E
abbrev vertical := LinearMap.ker r.toFirst

theorem dim_vertical : finrank ℂ r.H + finrank ℂ r.vertical = finrank ℂ r.E := by
  have eq : LinearMap.range r.toFirst = r.H := by
    ext u
    rw [H_mem]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨_,z.property⟩
    · rintro ⟨v,hv⟩
      exact ⟨⟨(u,v),hv⟩,rfl⟩
  rw [← eq]
  exact r.toFirst.finrank_range_add_finrank_ker

theorem vert_mem (v : r.vertical) : ((0 : V),v.val.val.2) ∈ r.E := by
  have e : v.val.val.1 = 0 := v.property
  rw [← e]
  exact v.val.property

theorem vert_inj {v : r.vertical} (hv : v.val.val.2 = 0) : v = 0 :=
  Subtype.ext (Subtype.ext (Prod.ext (show v.val.val.1 = 0 from v.property) hv))

def verticalArray : (Fin 4 → r.vertical) →ₗ[ℂ] M4 ℂ where
  toFun w := Matrix.of fun i => (w i).val.val.2
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private theorem fourfold (T : Type) [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T] :
    finrank ℂ (Fin 4 → T) = 4 * finrank ℂ T := by simp [Module.finrank_pi_fintype]

theorem vert_rank (cov : r.Covered) :
    4 * finrank ℂ r.vertical ≤ finrank ℂ r.J := by
  have sub : LinearMap.range r.verticalArray ≤ r.J := by
    rintro _ ⟨w,rfl⟩
    have eq : r.verticalArray w =
        ∑ i : Fin 4, vecMulVec (Pi.single i 1) (w i).val.val.2 := by
      ext i k
      simp [Matrix.sum_apply,vecMulVec_apply,Pi.single_apply]
      rfl
    rw [eq]
    exact r.J.sum_mem (fun i _ => r.vertical_in_J cov (r.vert_mem (w i)) _)
  have inj : Function.Injective r.verticalArray := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w h
    funext i
    apply r.vert_inj
    funext k
    exact congrArg (fun M : M4 ℂ => M i k) h
  have le := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj] at le
  exact (fourfold r.vertical).symm.le.trans le

theorem vert_nonzero (h : finrank ℂ r.H < finrank ℂ r.E) :
    ∃ v : V, ((0 : V),v) ∈ r.E ∧ v ≠ 0 := by
  have dim := r.dim_vertical
  have ne : r.vertical ≠ ⊥ := by
    intro bad
    rw [bad,finrank_bot] at dim
    omega
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  exact ⟨_,r.vert_mem ⟨v,hv⟩,fun eq => nv (congrArg Subtype.val
    (r.vert_inj (v := ⟨v,hv⟩) eq))⟩

theorem tight_vertical (cov : r.Covered) (h : finrank ℂ r.H < finrank ℂ r.E) :
    finrank ℂ r.H + 3 ≤ finrank ℂ r.J := by
  obtain ⟨t,ht,ne⟩ := r.vert_nonzero h
  exact r.vertical_bound cov ht ne

end Rank41.Radial

#print axioms Rank41.Radial.dim_E_D
#print axioms Rank41.Radial.vert_rank
