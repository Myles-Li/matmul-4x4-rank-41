import DoubleView

/-! # Vertical directions and equality in the simultaneous projection bound -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


abbrev W := r.E.comap (LinearMap.inr ℂ V V)

theorem mem_W {w : V} : w ∈ r.W ↔ ((0 : V),w) ∈ r.E := Iff.rfl

theorem dimW : finrank ℂ r.H + finrank ℂ r.W = finrank ℂ r.E := by
  let L := (((LinearMap.snd ℂ V V).domRestrict r.E).domRestrict r.vertical).codRestrict
    r.W (fun v => r.vert_mem v)
  have inj : Function.Injective L := fun v w h => Subtype.ext (Subtype.ext (Prod.ext
    ((show v.val.val.1 = 0 from v.property).trans (show w.val.val.1 = 0 from w.property).symm)
    (congrArg Subtype.val h)))
  have su : Function.Surjective L := fun v => ⟨⟨⟨(0,v.val),v.property⟩,rfl⟩,rfl⟩
  rw [← (LinearEquiv.ofBijective L ⟨inj,su⟩).finrank_eq]
  exact r.dim_vertical

abbrev edges : r.E →ₗ[ℂ] r.J := r.edge.codRestrict r.J (fun z => r.from_E z.property)
abbrev blind := LinearMap.ker (r.look.domRestrict r.J)
abbrev joined := r.W.prod r.W

theorem edges_le : LinearMap.range r.edges ≤ r.blind := by
  rintro _ ⟨z,rfl⟩
  change r.look (vecMulVec r.p z.val.1 - vecMulVec r.x z.val.2) = 0
  rw [map_sub,r.look_p,r.look_x,sub_zero]

theorem dim_edges : finrank ℂ (LinearMap.range r.edges) = finrank ℂ r.E := by
  have inj : Function.Injective r.edges := fun _ _ e => r.edge_inj (congrArg Subtype.val e)
  exact LinearMap.finrank_range_of_inj inj

theorem lift_vertical (cov : r.Covered) {u v : V} (hu : u ∈ r.W) (hv : v ∈ r.W) :
    vecMulVec r.d u + vecMulVec r.e v ∈ r.J ∧
    r.look (vecMulVec r.d u + vecMulVec r.e v) = (u,v) := by
  refine ⟨r.J.add_mem (r.vertical_in_J cov hu _) (r.vertical_in_J cov hv _),?_⟩
  rw [map_add,look_outer,look_outer,show r.obs r.d = 1 from r.g.ad,
    show r.obs r.e = 0 from r.g.ae,show r.obsN r.d = 0 from r.g.nd,
    show r.obsN r.e = 1 from r.g.ne,one_smul,one_smul,zero_smul,zero_smul]
  exact Prod.ext (add_zero _) (zero_add _)

theorem joined_le (cov : r.Covered) : r.joined ≤ r.imageJ := by
  rintro ⟨u,v⟩ h
  obtain ⟨m,q⟩ := r.lift_vertical cov (u := u) (v := v) h.1 h.2
  exact ⟨⟨_,m⟩,q⟩

theorem dim_joined : finrank ℂ r.joined = 2 * finrank ℂ r.W := by
  let L : r.joined ≃ₗ[ℂ] r.W × r.W :=
    { toFun := fun z => (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩)
      invFun := fun w => ⟨(w.1.val,w.2.val),w.1.property,w.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [L.finrank_eq,finrank_prod,← two_mul]

theorem dim_blind : finrank ℂ r.imageJ + finrank ℂ r.blind = finrank ℂ r.J :=
  (r.look.domRestrict r.J).finrank_range_add_finrank_ker

theorem vertical_estimate (cov : r.Covered) :
    finrank ℂ r.E + 2 * finrank ℂ r.W ≤ finrank ℂ r.J := by
  rw [← dim_edges,← dim_joined,← dim_blind,add_comm]
  exact Nat.add_le_add (Submodule.finrank_mono (r.joined_le cov)) (Submodule.finrank_mono r.edges_le)

structure Tight : Prop where
  cov : r.Covered
  full : r.H = ⊤
  exact_size : finrank ℂ r.J ≤ finrank ℂ r.E + 2 * finrank ℂ r.W

theorem tight_equal (h : r.Tight) :
    LinearMap.range r.edges = r.blind ∧ r.joined = r.imageJ := by
  have a := Submodule.finrank_mono r.edges_le
  have b := Submodule.finrank_mono (r.joined_le h.cov)
  have c := h.exact_size
  rw [← dim_edges,← dim_joined,← dim_blind] at c
  exact ⟨Submodule.eq_of_le_of_finrank_le r.edges_le (by omega),
    Submodule.eq_of_le_of_finrank_le (r.joined_le h.cov) (by omega)⟩

end Rank41.Radial

#print axioms Rank41.Radial.tight_equal
#print axioms Rank41.Radial.vertical_estimate
