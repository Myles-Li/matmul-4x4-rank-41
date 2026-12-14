import ExtnTail

/-! # A space of responses with at most two nonphysical directions

An exchange-symmetric family cannot use a physical row. Once one such family
has rank two, every other symmetric family has the same ambient two-plane.
-/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

abbrev Channel := T →ₗ[ℂ] Mat4
abbrev Sheet := T →ₗ[ℂ] Channel

def rowsAt (τ : T →ₗ[ℂ] V) : V →ₗ[ℂ] Channel where
  toFun u := (colOuter u).comp τ
  map_add' _ _ := LinearMap.ext fun _ => vecMulVec_add _ _ _
  map_smul' _ _ := LinearMap.ext fun _ => vecMulVec_smul _ _ _

theorem rowsAt_apply (τ : T →ₗ[ℂ] V) (u : V) (x : T) :
    rowsAt τ u x = vecMulVec (τ x) u := rfl

structure Room where
  τ : T →ₗ[ℂ] V
  onto : Function.Surjective τ
  K : Submodule ℂ Channel
  size : finrank ℂ K ≤ 6
  physical : LinearMap.range (rowsAt τ) ≤ K

structure Plays (R : Room) (A : Sheet) : Prop where
  inside : LinearMap.range A ≤ R.K
  swap : ∀ x y, A x y = A y x

namespace Room

abbrev row (R : Room) := rowsAt R.τ
abbrev usual (R : Room) := LinearMap.range R.row

theorem row_inj (R : Room) : Function.Injective R.row := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨x,hx⟩ := R.onto unit0
  have e : vecMulVec (R.τ x) u = 0 := LinearMap.congr_fun hu x
  rw [hx,vecMulVec_eq_zero] at e
  exact e.resolve_left (by simp [unit0])

theorem dim_rows (R : Room) : finrank ℂ R.usual = 4 :=
  (LinearMap.finrank_range_of_inj R.row_inj).trans dimV

theorem narrow (R : Room) (D : Submodule ℂ T) {a : V}
    (h : ∀ x ∈ D, R.τ x ∈ ray a) : finrank ℂ D ≤ 3 := by
  let L := R.τ.domRestrict D
  have le : LinearMap.range L ≤ ray a := by rintro _ ⟨x,rfl⟩; exact h _ x.property
  have small := (Submodule.finrank_mono le).trans (dim_ray _)
  have sub : (LinearMap.ker L).map D.subtype ≤ LinearMap.ker R.τ := by
    rintro _ ⟨x,hx,rfl⟩; exact hx
  have d := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at d
  have t := R.τ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr R.onto,finrank_top,dimV,dimT] at t
  have q := L.finrank_range_add_finrank_ker
  omega

theorem room_bound (R : Room) {D : Submodule ℂ Channel} (sub : D ≤ R.K)
    (dis : ∀ x ∈ D, x ∈ R.usual → x = 0) : finrank ℂ D ≤ 2 := by
  have low : D ⊓ R.usual = ⊥ := eq_bot_iff.mpr fun x h => dis x h.1 h.2
  have h := Submodule.finrank_sup_add_finrank_inf_eq D R.usual
  rw [low,finrank_bot,R.dim_rows] at h
  have t := (Submodule.finrank_mono (sup_le sub R.physical)).trans R.size
  change finrank ℂ (D ⊔ R.usual : Submodule ℂ Channel) ≤ 6 at t
  omega

end Room

namespace Plays
variable {R : Room} {A B : Sheet}

theorem many (p : Plays R A) : 4 ≤ finrank ℂ (R.usual.comap A) := by
  let L := A.coprod (-R.row)
  let K := LinearMap.ker L
  have sub : LinearMap.range L ≤ R.K := by
    rintro _ ⟨⟨u,v⟩,rfl⟩
    exact R.K.add_mem (p.inside ⟨u,rfl⟩) (R.K.neg_mem (R.physical ⟨v,rfl⟩))
  let f := (LinearMap.fst ℂ T V).domRestrict K
  have e (x : K) : R.row x.val.2 = A x.val.1 :=
    (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact x.property)).symm
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Prod.ext h (R.row_inj (by rw [e,e,show x.val.1 = y.val.1 from h])))
  have se : LinearMap.range f ≤ R.usual.comap A := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,e x⟩
  have lo := Submodule.finrank_mono se
  rw [LinearMap.finrank_range_of_inj inj] at lo
  have t := (Submodule.finrank_mono sub).trans R.size
  have d := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := T × V) (V₂ := Channel) L
  rw [finrank_prod,dimT,dimV] at d
  unfold K at lo
  omega

theorem zero (p : Plays R A) {x : T} (h : A x ∈ R.usual) : A x = 0 := by
  obtain ⟨u,hu⟩ := h
  rw [← hu]
  suffices u = 0 by rw [this,map_zero]
  by_contra n
  apply Nat.not_le_of_lt p.many
  apply R.narrow _ (a := R.τ x)
  intro y hy
  obtain ⟨v,hv⟩ := hy
  apply column_ray (v := v) _ n
  change R.row u y = R.row v x
  rw [hu,hv,p.swap]

theorem small (p : Plays R A) : rk A ≤ 2 := by
  apply R.room_bound p.inside
  rintro _ ⟨x,rfl⟩
  exact p.zero

theorem wide (p : Plays R A) : 4 ≤ finrank ℂ (LinearMap.ker A) := by
  have t := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := T) (V₂ := Channel) A
  rw [dimT] at t
  have h := p.small
  unfold rk at h
  omega

theorem fill (p : Plays R A) (a : 2 ≤ rk A) : LinearMap.range A ⊔ R.usual = R.K := by
  have low : LinearMap.range A ⊓ R.usual = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,rfl⟩,h⟩
    exact p.zero h
  apply Submodule.eq_of_le_of_finrank_le (sup_le p.inside R.physical)
  have t := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) R.usual
  rw [low,finrank_bot,R.dim_rows] at t
  unfold rk at a
  exact R.size.trans (show 6 ≤ finrank ℂ (LinearMap.range A ⊔ R.usual : Submodule ℂ Channel) by omega)

theorem agree (p : Plays R A) (a : 2 ≤ rk A) (q : Plays R B) :
    LinearMap.range B ≤ LinearMap.range A := by
  let D := LinearMap.ker A
  have eq (x : T) : ∃ u v, A u + R.row v = B x := by
    have k : B x ∈ LinearMap.range A ⊔ R.usual := by rw [p.fill a]; exact q.inside ⟨x,rfl⟩
    obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,e⟩ := Submodule.mem_sup.mp k
    exact ⟨_,_,e⟩
  have ax (x) (hx : x ∈ D) (t) : A t x = 0 := by rw [p.swap,show A x = 0 from hx]; rfl
  have eqD (x) (hx : x ∈ D) : B x ∈ LinearMap.range A := by
    obtain ⟨u,v,e⟩ := eq x
    have z : v = 0 := by
      by_contra nv
      apply Nat.not_le_of_lt p.wide
      apply R.narrow D (a := R.τ x)
      intro y hy
      obtain ⟨u',v',e'⟩ := eq y
      apply column_ray (v := v') _ nv
      have t := q.swap x y
      rw [← e,← e',LinearMap.add_apply,LinearMap.add_apply,ax _ hy,ax _ hx,zero_add,zero_add] at t
      exact t
    rw [← e,z,map_zero,add_zero]
    exact ⟨_,rfl⟩
  let H := LinearMap.range (B.domRestrict D)
  have hA : H ≤ LinearMap.range A := by rintro _ ⟨x,rfl⟩; exact eqD _ x.property
  have hB : H ≤ LinearMap.range B := by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨u,v,e⟩ := eq x
  by_cases z : v = 0
  · rw [← e,z,map_zero,add_zero]; exact ⟨_,rfl⟩
  have two : 2 ≤ finrank ℂ H := by
    by_contra! small
    have ex : ∃ y : D, B y.val ≠ 0 := by
      by_contra! h
      apply Nat.not_le_of_lt p.wide
      apply R.narrow D (a := 0)
      intro y hy
      apply column_ray (v := 0) _ z
      have t := q.swap x y
      rw [← e,LinearMap.add_apply,ax _ hy,zero_add,h ⟨_,hy⟩,LinearMap.zero_apply] at t
      exact t.trans (vecMulVec_zero 0).symm
    obtain ⟨y,ny⟩ := ex
    have s : H = line (B y.val) := same_line (B.domRestrict D) (Nat.le_of_lt_succ small)
      (x := y) ny
    apply Nat.not_le_of_lt p.wide
    apply R.narrow D (a := R.τ y.val)
    intro w hw
    have d : B w ∈ line (B y.val) := by rw [← s]; exact ⟨⟨w,hw⟩,rfl⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp d
    apply column_ray (v := c • v) _ z
    rw [vecMulVec_smul]
    change R.row v w = c • R.row v y.val
    have t := LinearMap.congr_fun hc x
    rw [LinearMap.smul_apply,q.swap _ x,q.swap _ x,← e,LinearMap.add_apply,LinearMap.add_apply,
      ax _ hw,ax _ y.property,zero_add,zero_add] at t
    exact t.symm
  exact hA ((Submodule.eq_of_le_of_finrank_le hB (q.small.trans two)).ge ⟨_,rfl⟩)

end Plays
end Rank41.Extn

#print axioms Rank41.Extn.Plays.agree
