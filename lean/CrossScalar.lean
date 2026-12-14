import SurfaceReps

/-! # A single transverse motion of two injections -/

noncomputable section
namespace Rank41.Motion
open Module Matrix Rank41.Incidence

open Filter


variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

def DisjointPencil (P Q : X →ₗ[ℂ] T) : Prop :=
  Function.Injective P ∧ Function.Injective Q ∧ ∀ x, x ≠ 0 → ∀ c : ℂ, Q x ≠ c • P x

omit [FiniteDimensional ℂ X] in
theorem DisjointPencil.swap {P Q : X →ₗ[ℂ] T} (h : DisjointPencil P Q) :
    DisjointPencil Q P :=
  ⟨h.2.1,h.1,fun x nx => reverse_ne (fun e => nx (h.1 (e.trans (map_zero _).symm))) (h.2.2 x nx)⟩

theorem pencil_not_small {P Q : X →ₗ[ℂ] T} (h : DisjointPencil P Q)
    (D : Submodule ℂ T) (hp : LinearMap.range P ≤ D) (hq : LinearMap.range Q ≤ D)
    (pos : 0 < finrank ℂ X) (small : finrank ℂ D ≤ finrank ℂ X) : False := by
  let p := P.codRestrict D (fun x => hp ⟨x,rfl⟩)
  let q := Q.codRestrict D (fun x => hq ⟨x,rfl⟩)
  rcases singular_member p q pos small with ⟨x,nx,e⟩ | ⟨c,x,nx,e⟩
  · exact nx (h.1 ((show P x = 0 from congrArg Subtype.val e).trans (map_zero _).symm))
  · exact h.2.2 x nx c (congrArg Subtype.val e)

theorem tail_dim : finrank ℂ (LinearMap.ker head) = 2 := by
  have t := head.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective head from
    fun x => ⟨(x,0,0),rfl⟩),finrank_top,dimV,dimT] at t
  omega

theorem cross_scalar_zero {P Q : X →ₗ[ℂ] T} (h : DisjointPencil P Q) (d : 4 ≤ finrank ℂ X)
    (p q : X →ₗ[ℂ] ℂ) (ex : ∀ x y, q y • head (P x) + p x • head (Q y) =
      q x • head (P y) + p y • head (Q x)) (x : X) : p x = 0 := by
  by_contra nx
  by_cases dep : ∀ y, p y = 0 → q y = 0
  · let D := LinearMap.ker p
    let f := (Q - (q x / p x) • P).domRestrict D
    have m : LinearMap.range f ≤ LinearMap.ker head := by
      rintro _ ⟨⟨y,hy⟩,rfl⟩
      have a : p y = 0 := hy
      have t := ex x y
      rw [a,dep y a,zero_smul,zero_add,zero_smul,add_zero] at t
      change head (Q y - (q x / p x) • P y) = 0
      rw [map_sub,map_smul,sub_eq_zero,div_eq_inv_mul,← smul_smul,← t,inv_smul_smul₀ nx]
    have inj : Function.Injective f := by
      apply (injective_iff_map_eq_zero _).mpr
      intro y e
      apply Subtype.ext
      by_contra ny
      exact h.2.2 y.val ny (q x / p x) (sub_eq_zero.mp e)
    have t := (Submodule.finrank_mono m).trans tail_dim.le
    rw [LinearMap.finrank_range_of_inj inj] at t
    have c := p.finrank_range_add_finrank_ker
    have w := (Submodule.finrank_le (LinearMap.range p)).trans (finrank_self ℂ).le
    unfold D at t
    omega
  push Not at dep
  obtain ⟨y,py,qy⟩ := dep
  let D := LinearMap.ker (p.prod q)
  have dl : 2 ≤ finrank ℂ D := by
    have c := (p.prod q).finrank_range_add_finrank_ker
    have w := Submodule.finrank_le (LinearMap.range (p.prod q))
    rw [finrank_prod,finrank_self] at w
    unfold D
    omega
  have a (z : D) : head (P z.val) = 0 ∧ head (Q z.val) = 0 := by
    have pz : p z.val = 0 := congrArg Prod.fst (show p.prod q z.val = 0 from z.property)
    have qz : q z.val = 0 := congrArg Prod.snd (show p.prod q z.val = 0 from z.property)
    have c := ex z.val y
    rw [py,pz,qz,zero_smul,zero_smul,zero_smul,add_zero,add_zero] at c
    have k := (smul_eq_zero.mp c).resolve_left qy
    have t := ex z.val x
    rw [pz,qz,k,zero_smul,zero_smul,smul_zero,zero_add,zero_add] at t
    exact ⟨k,(smul_eq_zero.mp t.symm).resolve_left nx⟩
  have j : DisjointPencil (P.domRestrict D) (Q.domRestrict D) :=
    ⟨fun _ _ e => Subtype.ext (h.1 e),fun _ _ e => Subtype.ext (h.2.1 e),
      fun z nz => h.2.2 z.val (fun e => nz (Subtype.ext e))⟩
  apply pencil_not_small j (LinearMap.ker head) _ _ (by omega) (tail_dim.le.trans dl)
  · rintro _ ⟨z,rfl⟩; exact (a z).1
  · rintro _ ⟨z,rfl⟩; exact (a z).2

end Rank41.Motion

#print axioms Rank41.Motion.cross_scalar_zero
