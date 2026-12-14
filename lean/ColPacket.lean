import ColSquares
import ColNormalized

/-! # Two ways to recover a fixed output row from squares -/

noncomputable section
namespace Rank41.Column
open Module Matrix Rank41.Incidence

open Restriction Pencil Radial


variable {ι X : Type} [Fintype ι] [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

structure Packet (x R : X →ₗ[ℂ] V) (A : X →ₗ[ℂ] ι → ℂ) (W : (ι → ℂ) →ₗ[ℂ] Mat4) : Prop where
  onto : Function.Surjective x
  polar : ∀ a b, W (A a * A b) = vecMulVec (x a) (R b) + vecMulVec (x b) (R a)
  live : ∀ i, ∃ a, A a i ≠ 0

variable {x R : X →ₗ[ℂ] V} {A : X →ₗ[ℂ] ι → ℂ} {W : (ι → ℂ) →ₗ[ℂ] Mat4}

def rowLine (h : V) := LinearMap.range (colOuter h)
theorem rowLine_mem (x h : V) : vecMulVec x h ∈ rowLine h := ⟨x,rfl⟩

namespace Packet
variable (q : Packet x R A W)
include q

omit [Fintype ι] [FiniteDimensional ℂ X] in
theorem lost {b : X} (n : R b ≠ 0) (a : X) (e : A a = 0) : x a = 0 ∧ R a = 0 := by
  have p (u : X) : vecMulVec (x a) (R u) + vecMulVec (x u) (R a) = 0 := by
    rw [← q.polar,e,zero_mul,map_zero]
  have k := p a
  rw [← two_smul ℂ] at k
  rcases vecMulVec_eq_zero.mp ((smul_eq_zero.mp k).resolve_left (by norm_num)) with z|z
  · obtain ⟨u,h⟩ := q.onto (R b)
    have g := p u
    rw [z,zero_vecMulVec,zero_add,h] at g
    exact ⟨z,(vecMulVec_eq_zero.mp g).resolve_left n⟩
  have g := p b
  rw [z,vecMulVec_zero,add_zero] at g
  exact ⟨(vecMulVec_eq_zero.mp g).resolve_right n,z⟩

omit [Fintype ι] [FiniteDimensional ℂ X] in
theorem size : rk x = 4 := by rw [rk,LinearMap.range_eq_top.mpr q.onto,finrank_top,dimV]

omit [Fintype ι] [FiniteDimensional ℂ X] in
theorem component (v : V) (a b : X) :
    (atCol v ∘ₗ W) (A a * A b) =
    (dotLeft v ∘ₗ R) a • x b + (dotLeft v ∘ₗ R) b • x a := by
  simp only [LinearMap.comp_apply,q.polar,map_add,atCol_apply,outer_apply]
  rw [add_comm,dotProduct_comm (R a),dotProduct_comm (R b)]
  rfl

theorem single_row {u : X} {v : V} (nu : R u ≠ 0) (e : v ⬝ᵥ R u = 1)
    (small : Fintype.card ι ≤ 7 ∨ (Fintype.card ι ≤ 10 ∧ x u = 0)) :
    ∀ a, R a = (v ⬝ᵥ R a) • R u := by
  let t := dotLeft v ∘ₗ R
  have one : t u = 1 := e
  let Y := LinearMap.ker t
  let P := (⊤ : Submodule ℂ (ι → ℂ))
  let f := atCol v ∘ₗ W
  let D := P ⊓ LinearMap.ker f
  have rank : rk x + finrank ℂ D ≤ Fintype.card ι := by
    have k := square_step A x t f P (fun _ _ => Submodule.mem_top) (q.component v)
      u (one.trans_ne one_ne_zero)
    rwa [finrank_top,finrank_pi] at k
  have kill (b : Y) : R b = 0 := by
    by_contra nb
    obtain ⟨w,hw⟩ := normalized_dot nb
    let g := dotLeft w ∘ₗ R.domRestrict Y
    have s (a b : Y) : A a.val * A b.val ∈ D := by
      refine ⟨Submodule.mem_top,LinearMap.mem_ker.mpr ?_⟩
      change (atCol v ∘ₗ W) _ = 0
      rw [q.component,show (dotLeft v ∘ₗ R) a.val = 0 from a.property,
        show (dotLeft v ∘ₗ R) b.val = 0 from b.property,zero_smul,zero_smul,add_zero]
    have i : g b ≠ 0 := ((dotProduct_comm w (R b)).trans hw).trans_ne one_ne_zero
    have c := eval_cost (A.domRestrict Y) (x.domRestrict Y)
      (fun a p => (q.lost nu a.val p).1) g (atCol w ∘ₗ W) D s
      (fun a b => q.component w a.val b.val) b i
    have l := drop_one (x.domRestrict Y) g
    have h := q.size
    rcases small with p|⟨p,k⟩
    · have j : rk x ≤ 1 + rk (x.domRestrict Y) := drop_one x t
      omega
    have j : Function.Surjective (x.domRestrict Y) := by
      intro a
      obtain ⟨d,rfl⟩ := q.onto a
      refine ⟨⟨d - t d • u,LinearMap.mem_ker.mpr ?_⟩,?_⟩
      · rw [map_sub,map_smul,one,smul_eq_mul,mul_one,sub_self]
      change x (d - t d • u) = x d
      rw [map_sub,map_smul,k,smul_zero,sub_zero]
    have d : rk (x.domRestrict Y) = 4 := by
      rw [rk,LinearMap.range_eq_top.mpr j,finrank_top,dimV]
    omega
  intro a
  have e := kill ⟨a - t a • u,LinearMap.mem_ker.mpr (by
    rw [map_sub,map_smul,one,smul_eq_mul,mul_one,sub_self])⟩
  change R (a - t a • u) = 0 at e
  rw [map_sub,map_smul,sub_eq_zero] at e
  exact e

end Packet

end Rank41.Column

#print axioms Rank41.Column.Packet.single_row
