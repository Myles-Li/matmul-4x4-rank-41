import CubLines

/-! # Distinct lines require two independent limiting rows -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {r : Radial 40} {D H : Submodule ℂ V} {z : perp r.y}

theorem component_meet (a : Component r D) (b : Component r H) :
    ∃ z : perp r.y, z ≠ 0 ∧ z.val ∈ D ∧ z.val ∈ H := by
  have l := Submodule.finrank_mono (sup_le a.inside b.inside)
  have p := Submodule.finrank_sup_add_finrank_inf_eq D H
  rw [a.dim,b.dim] at p
  rw [perp_dim r.g.toFrame.right_ne] at l
  obtain ⟨z,hz,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show D ⊓ H ≠ ⊥ from fun e => by rw [e,finrank_bot] at p; omega)
  exact ⟨⟨z,a.inside hz.1⟩,fun e => n (congrArg Subtype.val e),hz⟩

theorem component_normal (a : Component r D) (b : Component r H) (e : D ≠ H) :
    ∃ p ∈ ann D, ∃ x ∈ H, p ⬝ᵥ x ≠ 0 := by
  have k : ¬ H ≤ D := fun l => e (Submodule.eq_of_le_of_finrank_le l
    (a.dim.le.trans b.dim.ge)).symm
  obtain ⟨x,hx,nx⟩ := SetLike.not_le_iff_exists.mp k
  obtain ⟨p,hp,m⟩ := separate_vec nx
  exact ⟨p,ann_iff.mpr fun w hw => (dotProduct_comm _ _).trans (m _ hw),x,hx,
    fun c => hp ((dotProduct_comm _ _).trans c)⟩

theorem incompatible (a : Component r D) (b : Component r H) (e : D ≠ H)
    (h : Context r) (P : r.Projection) (nz : z ≠ 0) (hz : z.val ∈ D) (kz : z.val ∈ H)
    {u : V} (nu : u ≠ 0) (su : u ∈ r.slots z)
    (l : ∀ c ∈ ann D, rk (P.slices z u c) ≤ 1)
    (m : ∀ c ∈ ann H, rk (P.slices z u c) ≤ 1) : False := by
  obtain ⟨p,hp,x,hx,nx⟩ := component_normal a b e
  obtain ⟨q,hq,y,hy,ny⟩ := component_normal b a e.symm
  have nb : Radial.FreeRow r.y p := ⟨x,b.inside hx,nx⟩
  have nc : Radial.normalPair r.y p q := ⟨y,a.inside hy,ann_iff.mp hp _ hy,ny⟩
  have eq := Radial.normal_triple r.g.toFrame.right_ne nb nc z nz
    (ann_iff.mp hp _ hz) (ann_iff.mp hq _ kz)
  let L := P.slices z u
  let Y := LinearMap.range (L r.y)
  let U := LinearMap.range (L p)
  let W := LinearMap.range (L q)
  let R := Y ⊔ U ⊔ W
  have contains (t : V) (ht : t ∈ perp z.val) (v : V) : L t v ∈ R := by
    let S := R.comap ((LinearMap.applyₗ v).comp L)
    have g : perp z.val ≤ S := by
      rw [← eq]
      exact sup_le (sup_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (show L r.y v ∈ R from Submodule.mem_sup_left (Submodule.mem_sup_left ⟨v,rfl⟩)))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (show L p v ∈ R from Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v,rfl⟩))))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr
          (show L q v ∈ R from Submodule.mem_sup_right ⟨v,rfl⟩))
    exact g ht
  obtain ⟨v,av⟩ := r.slotmem.mp su
  have top : R = ⊤ := P.slice_full h.rich.reg (by decide) h.rich.strong.cov nz nu av R
    (fun c hc => contains c ((dotProduct_comm _ _).trans hc))
  have small : finrank ℂ R ≤ 1+1+1 := by
    apply le_trans ((Y ⊔ U).finrank_add_le_finrank_add_finrank W)
    apply Nat.add_le_add _ (m _ hq)
    exact (Y.finrank_add_le_finrank_add_finrank U).trans
      (Nat.add_le_add (l _ (ann_iff.mpr fun _ j => a.inside j)) (l _ hp))
  rw [top,finrank_top,dimV] at small
  contradiction

theorem Component.missing (a : Component r D) (h : Context r) (hz : z.val ∈ D)
    (u v : V) :
    ∃ T : Submodule ℂ V, finrank ℂ T = 3 ∧ T ⊓ perp r.y = D ∧
      ground r.F (r.missing z u ∩ r.missing z v) ≤ T := by
  obtain ⟨s,ds,t,c,e⟩ := a.support h
  have m (w : V) : s ⊆ r.missing z w := by
    intro i hi
    exact (r.missing_iff _).mpr ⟨c.ge (outer_columns (show z.val ∈ ground r.F s from
      (show z.val ∈ ground r.F s ⊓ perp r.y from e.ge hz).1) w) i hi,
      Finset.disjoint_left.mp ds hi⟩
  refine ⟨_,t,e,carrier_le (show freeInputs _ _ ≤ columnsIn (ground r.F s) from ?_)⟩
  rw [← c]
  exact fun _ b i hi => b i (Finset.mem_inter.mpr ⟨m u hi,m v hi⟩)

theorem Component.unique (a : Component r D) (b : Component r H) (h : Context r) : D = H := by
  by_contra e
  obtain ⟨z,nz,hz,kz⟩ := component_meet a b
  obtain ⟨P⟩ := r.projection_exists h.dim
  obtain ⟨u,su,nu,l⟩ := a.row h P nz hz
  obtain ⟨v,sv,nv,m⟩ := b.row h P nz kz
  have outside : v ∉ ray u := by
    intro inside
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp inside
    have n : c ≠ 0 := fun t => nv (by rw [t,zero_smul])
    apply incompatible a b e h P nz hz kz nu su l
    intro j hj
    apply le_trans _ (m _ hj)
    rw [map_smul,LinearMap.smul_apply]
    exact rk_mono (fun x h => (smul_eq_zero.mp (show c • P.slices z u j x = 0 from h)).resolve_left n)
  obtain ⟨A,p,t,i⟩ := a.missing h hz u v
  obtain ⟨B,q,s,j⟩ := b.missing h kz u v
  have neq : A ≠ B := fun f => e (t.symm.trans (by rw [f,s]))
  have lt : A ⊓ B < A := lt_of_le_of_ne inf_le_left fun k =>
    neq (Submodule.eq_of_le_of_finrank_le (inf_eq_left.mp k) (q.le.trans p.ge))
  have d := Submodule.finrank_lt_finrank_of_lt lt
  have m := Submodule.finrank_sup_add_finrank_inf_eq A B
  have y := Submodule.finrank_le (A ⊔ B : Submodule ℂ V)
  rw [dimV] at y
  exact no_cross h.rich h.sel h.dim nz nu outside su sv (D := A ⊓ B) (by omega) (le_inf i j)

end Rank41.Cub

#print axioms Rank41.Cub.Component.unique
