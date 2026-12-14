import RowFrame
import EigenAvoidance

/-! # Pure directions and independent mixed lifts -/

noncomputable section
namespace Rank41
open Matrix Module Incidence

structure Pure (A N : R) (x y d e p : V) (q : V →ₗ[ℂ] ℂ) : Prop where
  ap : A (vecMulVec p y) = 0
  np : N (vecMulVec p y) = 0
  qx : q x = 0
  qd : q d = 0
  qe : q e = 0
  qp : q p ≠ 0

namespace Pure
variable {A N : R} {x y d e c p : V} {q : V →ₗ[ℂ] ℂ}

theorem choose (fr : Frame A N x y d e c) : ∃ p q, Pure A N x y d e p q := by
  obtain ⟨f,fx⟩ := detecting_form fr.left_ne
  obtain ⟨p,ap,np,fp,hp⟩ := common_zero_three (evalCol A y) (evalCol N y) f
  obtain ⟨g,gp⟩ := detecting_form hp
  let r := g - (g x / f x) • f
  have rx : r x = 0 := by simp [r,div_mul_cancel₀ _ fx]
  have rp : r p ≠ 0 := by simpa [r,fp]
  let q := r - r d • evalCol A y - r e • evalCol N y
  refine ⟨p,q,ap,np,?_,?_,?_,?_⟩
  · simp [q,fr.ax,fr.nx,rx]
  · simp [q,fr.ad,fr.nd]
  · simp [q,fr.ae,fr.ne]
  · simp only [q,LinearMap.sub_apply,LinearMap.smul_apply,ap,np,smul_zero,sub_zero]
    exact rp

theorem independent (P : Pure A N x y d e p q) (k : ℂ) : p ≠ k • x := by
  intro eq
  exact P.qp (by rw [eq,map_smul,P.qx,smul_zero])

theorem apart (fr : Frame A N x y d e c) (P : Pure A N x y d e p q)
    {u : V} (hu : A (vecMulVec x u) ≠ 0) (v : V) {k : ℂ} (hk : k ≠ 0) :
    Apart x (lift A N x d e u) (lift A N x d e v + k • p) := by
  intro r s t eq
  have a := congrArg q eq
  have hs : s = 0 := by simpa [lift,P.qx,P.qd,P.qe,hk,P.qp] using a
  subst s
  have g := congrArg (evalCol A y) eq
  simp only [zero_smul,add_zero,lift,map_smul,map_neg,map_add,evalCol_apply,
    fr.ad,fr.ae,fr.ax,smul_eq_mul,mul_one,mul_zero,add_zero] at g
  exact ⟨(mul_eq_zero.mp g).resolve_right (neg_ne_zero.mpr hu),rfl⟩

end Pure

variable {ι : Type*} {F : Square ℂ ι} {i j : ι} {x y d e c p : V}
  {q : V →ₗ[ℂ] ℂ}

theorem GeneralPoint.pure_respects (g : GeneralPoint F i j x y d e c)
    (P : Pure (F.left i) (F.left j) x y d e p q) :
    Respects F (vecMulVec x y) (vecMulVec p y) := by
  have z : tangent x y p 0 = vecMulVec p y := by simp [tangent]
  rw [← z]
  exact g.inactive p 0 (by rw [z,P.ap]) (by rw [z,P.np])

theorem mixed_shift (x y a b p : V) (k : ℂ) :
    tangent x y (a + k • p) b = tangent x y a b + k • vecMulVec p y := by
  rw [tangent,tangent,add_vecMulVec,smul_vecMulVec]
  abel

theorem GeneralPoint.shift_respects (g : GeneralPoint F i j x y d e c)
    (P : Pure (F.left i) (F.left j) x y d e p q)
    (b : V) (k : ℂ) :
    Respects F (vecMulVec x y)
      (tangent x y (lift (F.left i) (F.left j) x d e b + k • p) b) := by
  obtain ⟨a,n⟩ := lift_eq g.toFrame b
  apply g.inactive
  · rw [mixed_shift,map_add,map_smul,a,P.ap,smul_zero,add_zero]
  · rw [mixed_shift,map_add,map_smul,n,P.np,smul_zero,add_zero]

end Rank41
