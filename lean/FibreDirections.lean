import MixedFibre

/-! # An obstruction of dimension below four forces a constant row -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {G : Square ℂ ι} {D : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y : V}

open Pencil
variable {z w a b : V}

theorem apart_vectors (ha : a ∉ ray y) (hb : b ∉ ray y ⊔ ray a) : Apart y a b := by
  intro u v t e
  have nv : v = 0 := by
    by_contra h
    have k : v • b ∈ ray y ⊔ ray a := by
      rw [eq_sub_iff_add_eq'.mpr e]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left ((ray y).smul_mem _ (in_ray _)))
        (Submodule.mem_sup_right ((ray a).smul_mem _ (in_ray _)))
    exact hb ((Submodule.smul_mem_iff _ h).mp k)
  rw [nv,zero_smul,add_zero] at e
  refine ⟨?_,nv⟩
  by_contra h
  exact ha (((ray y).smul_mem_iff h).mp (e.symm ▸ (ray y).smul_mem t (in_ray y)))

theorem three_zeros (U : Submodule ℂ Mat4) (nx : x ≠ 0)
    (nz : z ∉ ray x) (nw : w ∉ ray x ⊔ ray z)
    (l : ∀ v ∈ U, v *ᵥ x = 0 ∧ v *ᵥ z = 0 ∧ v *ᵥ w = 0) :
    finrank ℂ U ≤ 4 := by
  let K := ray x ⊔ ray z
  let P := K ⊔ ray w
  have d := Submodule.finrank_lt_finrank_of_lt (show ray x < K from
    lt_of_le_of_ne le_sup_left (fun e => nz (e.ge (Submodule.mem_sup_right (in_ray z)))))
  have u := Submodule.finrank_lt_finrank_of_lt (show K < P from
    lt_of_le_of_ne le_sup_left (fun e => nw (e.ge (Submodule.mem_sup_right (in_ray w)))))
  have sx : finrank ℂ (ray x) = 1 := finrank_span_singleton nx
  let M := applyMat.domRestrict U
  have s (v : U) : P ≤ LinearMap.ker (M v) := by
    obtain ⟨i,k,t⟩ := l _ v.property
    exact sup_le (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr i)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr k))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr t)
  have inj : Function.Injective M := fun _ _ h => Subtype.ext (applyMat_inj h)
  have bound := rk_vanish M P s
  rw [rk,LinearMap.finrank_range_of_inj inj,dimV] at bound
  exact bound.trans (by omega)

theorem joint_vanish {Y : Type} [AddCommMonoid Y] [Module ℂ Y]
    (A B : LinearMap.ker (atCol x) →ₗ[ℂ] Y) (nx : x ≠ 0)
    (nz : z ∉ ray x) (nw : w ∉ ray x ⊔ ray z)
    (qA : finrank ℂ (LinearMap.range A) ≤ 3) (qB : finrank ℂ (LinearMap.range B) ≤ 3)
    (l : ∀ v, A v = 0 → B v = 0 → v.val *ᵥ z = 0 ∧ v.val *ᵥ w = 0) : False := by
  let : AddCommGroup Y := Module.addCommMonoidToAddCommGroup ℂ
  let R := A.prod B
  let U := (LinearMap.ker R).map (LinearMap.ker (atCol x)).subtype
  have bound : finrank ℂ U ≤ 4 := by
    apply three_zeros _ nx nz nw
    rintro _ ⟨v,hv,rfl⟩
    have e : R v = 0 := hv
    exact ⟨v.property,l v (congrArg Prod.fst e) (congrArg Prod.snd e)⟩
  unfold U at bound
  rw [Submodule.finrank_map_subtype_eq] at bound
  have i := R.finrank_range_add_finrank_ker
  have j := (atCol x).finrank_range_add_finrank_ker
  rw [dimM] at j
  have b4 := (Submodule.finrank_le (LinearMap.range (atCol x))).trans dimV.le
  have q : rk R ≤ 3+3 := (rk_prod A B).trans (Nat.add_le_add qA qB)
  unfold rk at q
  omega

theorem direction_limit (p : Point G D T x y) (c : CorrectOn G T)
    (m : MotionAt G T x y z a) (l : MotionAt G T x y w b)
    (size : rk (obstacle G x y) ≤ 3)
    (nz : z ∉ ray x) (nw : w ∉ ray x ⊔ ray z)
    (na : a ∉ ray y) : b ∈ ray y ⊔ ray a := by
  by_contra nb
  let A := movement G x y z a
  let B := movement G x y w b
  exact joint_vanish A B p.nx nz nw ((motion_size p c m).trans size)
    ((motion_size p c l).trans size) (fun M => mixed_clear p c m l (apart_vectors na nb)
      M.val M.property)

theorem fixed_row (p : Point G D T x y) (c : CorrectOn G T) (d : finrank ℂ D = 3)
    (f : 2 ≤ finrank ℂ (fiber T x)) (size : rk (obstacle G x y) ≤ 3)
    (z : V) (hz : z ∈ D) : vecMulVec z y ∈ T := by
  by_contra bad
  have nz : z ∉ ray x := by
    intro h
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp h
    exact bad (by rw [smul_vecMulVec]; exact T.smul_mem _ p.row)
  obtain ⟨w,hw,nw⟩ : ∃ w ∈ D, w ∉ ray x ⊔ ray z := by
    by_contra! h
    have a := (Submodule.finrank_mono (show D ≤ ray x ⊔ ray z from fun i m => h i m)).trans
      (dim_plane x z)
    omega
  obtain ⟨a,m⟩ := p.lift z hz
  obtain ⟨b,l⟩ := p.lift w hw
  have n : a ∉ fiber T x := fun v => bad ((T.sub_mem_iff_left v).mp m.1)
  have na : a ∉ ray y := fun h => n (((Submodule.span_singleton_le_iff_mem _ _).mpr p.row) h)
  have hb := direction_limit p c m l size nz nw na
  have sub : fiber T x ≤ ray y ⊔ ray a := by
    intro v hv
    have k : MotionAt G T x y w (b+v) := by
      rw [MotionAt,vecMulVec_add,← sub_sub]
      refine ⟨T.sub_mem l.1 hv,fun i e => ?_⟩
      rw [map_sub,l.2 i e,p.vert v hv i e,sub_zero]
    exact (Submodule.add_mem_iff_right _ hb).mp (direction_limit p c m k size nz nw na)
  exact n ((Submodule.eq_of_le_of_finrank_le sub ((dim_plane _ _).trans f)).ge
    (Submodule.mem_sup_right (in_ray a)))

end Rank41.Restriction

#print axioms Rank41.Restriction.fixed_row
