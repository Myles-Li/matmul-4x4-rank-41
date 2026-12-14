import ExtnBasis

/-! # Exchange on a first-order displacement of a square response -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

structure Angular where
  l : Form
  p : Form
  u : T
  one : l u = 1
  C : Mat4
  G : Channel
  silent : ∀ x ∈ joint l p, G x = 0
  R : T →ₗ[ℂ] V
  f : Form
  g : Form
  F : Channel
  swap : ∀ x y, vecMulVec y.1 (R x) + f x • l y • C + g x • G y + l x • F y =
      vecMulVec x.1 (R y) + f y • l x • C + g y • G x + l y • F x

namespace Angular

def value (a : Angular) (x y : T) :=
  vecMulVec y.1 (a.R x) + a.f x • a.l y • a.C + a.g x • a.G y + a.l x • a.F y

theorem joint_zero (a : Angular) {x} (h : x ∈ joint a.l a.p) : a.R x = 0 := by
  by_contra n
  apply Nat.not_le_of_lt (joint_dim a.l a.p)
  apply small_tail _ (a := x.1)
  intro y hy
  have e := a.swap x y
  simp only [joint_left h,joint_left hy,a.silent _ h,a.silent _ hy,zero_smul,smul_zero,add_zero] at e
  exact column_ray e n

theorem mixed (a : Angular) {x y : T} (hx : a.l x = 0) (hy : y ∈ joint a.l a.p) :
    vecMulVec y.1 (a.R x) = a.g y • a.G x := by
  have e := a.swap x y
  simp only [hx,joint_left hy,a.silent _ hy,a.joint_zero hy,vecMulVec_zero,zero_smul,smul_zero,
    add_zero,zero_add] at e
  exact e

theorem row_zero (a : Angular) {x} (hx : a.l x = 0) : a.R x = 0 := by
  by_contra n
  have small (z : T) (hz : z ∈ joint a.l a.p) (nz : a.g z ≠ 0) : False := by
    apply Nat.not_le_of_lt (joint_dim a.l a.p)
    apply small_tail _ (a := z.1)
    intro y hy
    apply column_ray (v := (a.g y / a.g z) • a.R x) _ n
    rw [vecMulVec_smul,a.mixed hx hy,a.mixed hx hz,smul_smul,div_mul_cancel₀ _ nz]
  apply Nat.not_le_of_lt (joint_dim a.l a.p)
  apply small_tail _ (a := 0)
  intro y hy
  apply column_ray (v := 0) _ n
  rw [a.mixed hx hy,not_ne_iff.mp (small y hy),zero_smul,vecMulVec_zero]

theorem row (a : Angular) (x) : a.R x = a.l x • a.R a.u := by
  have k := a.row_zero (x := x - a.l x • a.u)
    (by rw [map_sub,map_smul,a.one,smul_eq_mul,mul_one,sub_self])
  rwa [map_sub,map_smul,sub_eq_zero] at k

theorem field (a : Angular) {x} (h : x ∈ joint a.l a.p) :
    vecMulVec x.1 (a.R a.u) + a.F x = a.f x • a.C + a.g x • a.G a.u := by
  have e := a.swap a.u x
  simp only [a.one,one_smul,joint_left h,a.silent _ h,a.joint_zero h,vecMulVec_zero,zero_smul,
    smul_zero,add_zero,zero_add] at e
  exact e

theorem at_g (a : Angular) {Q : Quad} (q : Sym Q)
    (l : Q a.l ∈ joint a.l a.p) (p : Q a.p ∈ joint a.l a.p) :
    a.G (Q a.g) = a.g (Q a.l) • a.G a.u := by
  by_cases h : ∀ x, a.l x = 0 → a.G x = 0
  · have t := h (Q a.g - a.l (Q a.g) • a.u)
      (by rw [map_sub,map_smul,a.one,smul_eq_mul,mul_one,sub_self])
    rwa [map_sub,map_smul,q a.l a.g,sub_eq_zero] at t
  push Not at h
  obtain ⟨x,hx,nx⟩ := h
  have z (y) (hy : y ∈ joint a.l a.p) : a.g y = 0 := by
    have t := a.mixed hx hy
    rw [a.row_zero hx,vecMulVec_zero,eq_comm,smul_eq_zero] at t
    exact t.resolve_right nx
  have m : Q a.g ∈ joint a.l a.p := LinearMap.mem_ker.mpr
    (Prod.ext ((q a.l a.g).trans (z _ l)) ((q a.p a.g).trans (z _ p)))
  rw [a.silent _ m,z _ l,zero_smul]

theorem contraction (a : Angular) {Q : Quad} (q : Sym Q)
    (l : Q a.l ∈ joint a.l a.p) (p : Q a.p ∈ joint a.l a.p) :
    contract Q a.value = (2:ℂ) • (vecMulVec (Q a.l).1 (a.R a.u) + a.F (Q a.l)) := by
  have u : contract Q (fun x y => vecMulVec y.1 (a.R x)) =
      vecMulVec (Q a.l).1 (a.R a.u) := by
    apply Eq.trans _ (contract_smul Q a.l ((colOuter (a.R a.u)).comp head))
    apply contract_congr
    intro x y
    rw [a.row,vecMulVec_smul]
    rfl
  have v : contract Q (fun x y => a.f x • a.l y • a.C) = a.f (Q a.l) • a.C := by
    apply Eq.trans _ (contract_right q a.l (a.f.smulRight a.C))
    exact contract_congr fun _ _ => smul_comm _ _ _
  unfold value
  rw [contract_add,contract_add,contract_add,u,v,contract_smul Q a.g a.G,a.at_g q l p,
    contract_smul Q a.l a.F,two_smul]
  conv_rhs => rhs; rw [a.field l]
  abel

end Angular
end Rank41.Extn

#print axioms Rank41.Extn.Angular.contraction
