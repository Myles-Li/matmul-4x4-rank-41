import OuterSignals
import OuterRanks

/-! # The alternating identity inside a column fibre -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Filter Motion


variable {ι : Type} [Fintype ι] {G : Square ℂ ι} {D : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y : V}

variable {e : V} {B C Z : Mat4}

omit [Fintype ι] in
theorem alternating (kb : Stays G (vecMulVec x y) B)
    (kc : Stays G (vecMulVec x y) C) (kz : Stays G (vecMulVec x y) Z)
    {u v w : V} {L M N : Mat4}
    (a : Xword G x y L = pulse G e B u + pulse G e C v)
    (b : Xword G x y M = pulse G e Z u - pulse G e C w)
    (c : Xword G x y N = pulse G e Z v + pulse G e B w) :
    send G L Z = send G M B + send G N C := by
  funext i
  by_cases h : G.right i (vecMulVec x y) = 0
  · simp [kb i h,kc i h,kz i h]
  apply mul_left_cancel₀ h
  have p := congrFun a i
  have q := congrFun b i
  have r := congrFun c i
  simp only [Xword,pulse,pack,LinearMap.comp_apply,send_apply,Pi.add_apply,Pi.sub_apply,
    LinearMap.coe_mk,AddHom.coe_mk] at p q r ⊢
  linear_combination G.right i Z * p - G.right i B * q - G.right i C * r

theorem Point.equation (p : Point G D T x y) (c : CorrectOn G T)
    {z d : V} (hz : vecMulVec z y - vecMulVec x d ∈ T)
    (kz : Stays G (vecMulVec x y) (vecMulVec z y - vecMulVec x d))
    (a : e ⬝ᵥ x = 0) (l : e ⬝ᵥ z = 1) {b t : V}
    (hb : b ∈ fiber T x) (ht : t ∈ fiber T x)
    {u v w : V} (f : Fits G x y e (vecMulVec z y - vecMulVec x d))
    (i : p.signal c (p.pure c a hb) u + p.signal c (p.pure c a ht) v = 0)
    (j : p.signal c f u = p.signal c (p.pure c a ht) w)
    (k : p.signal c f v + p.signal c (p.pure c a hb) w = 0) :
    ∃ m : V, vecMulVec u b + vecMulVec v t = vecMulVec m y := by
  let R := reduced G x y
  let U := pulse G e (vecMulVec x b)
  let V' := pulse G e (vecMulVec x t)
  let W := pulse G e (vecMulVec z y - vecMulVec x d)
  have i' : R (U u + V' v) = 0 := by rw [map_add]; exact congrArg Subtype.val i
  have j' : R (W u - V' w) = 0 := by rw [map_sub,sub_eq_zero]; exact congrArg Subtype.val j
  have k' : R (W v + U w) = 0 := by rw [map_add]; exact congrArg Subtype.val k
  dsimp only [U,V',W] at i' j' k'
  obtain ⟨L,Lh,Lx⟩ := p.clear c i' (u := 0) (by
    rw [map_add,clear_pure c a hb,clear_pure c a ht,zero_add,zero_vecMulVec])
  obtain ⟨M,Mh,Mx⟩ := p.clear c j' (u := u) (by
    rw [map_sub,cross_pulse c hz a l,clear_pure c a ht,sub_zero])
  obtain ⟨N,Nh,Nx⟩ := p.clear c k' (u := v) (by
    rw [map_add,cross_pulse c hz a l,clear_pure c a hb,add_zero])
  have eq := congrArg (out G) (alternating (p.vert b hb) (p.vert t ht) kz Lh Mh Nh)
  have h (A : Mat4) (B : Mat4) (H : B ∈ T) : out G (send G A B) = A * B := c _ H _
  rw [map_add,h _ _ hz,h _ (vecMulVec x b) hb,h _ (vecMulVec x t) ht,
    Matrix.mul_sub,mul_vecMulVec,mul_vecMulVec,mul_vecMulVec,mul_vecMulVec,Lx,Mx,Nx,
    zero_vecMulVec,sub_zero] at eq
  exact ⟨_,eq.symm⟩

end Rank41.Restriction

#print axioms Rank41.Restriction.alternating
