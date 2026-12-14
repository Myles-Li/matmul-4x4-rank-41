import SlopePure

/-! # A pure tensor gives an eigenvector in degree three -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


def powered {U : Type} [AddCommMonoid U] [Module ℂ U] (z : V) (u : U) : V →ₗ[ℂ] U :=
  (dotLeft z).smulRight u

theorem powered_at {U : Type} [AddCommMonoid U] [Module ℂ U] (z : V) (u : U) (a : V) :
    powered z u a = (a ⬝ᵥ z) • u := by rw [dotProduct_comm];rfl

theorem powered_mem {U : Type} [AddCommMonoid U] [Module ℂ U] {z : V} {u : U}
    {S : Submodule ℂ (V →ₗ[ℂ] U)} (h : powered z u ∈ S) : powered z (powered z u) ∈ prolong S := by
  refine ⟨fun a => ?_,fun a b => ?_⟩
  · rw [powered_at];exact S.smul_mem _ h
  rw [powered_at,powered_at,LinearMap.smul_apply,LinearMap.smul_apply,
    powered_at,powered_at,smul_comm]

namespace Chart

theorem pure_weight {z : V} (e : r.y ⬝ᵥ z = 1) {u : Datum 40} (n : u ≠ 0)
    (h : rowTerm z u ∈ t.pool) :
    ∃ X : third t, X ≠ 0 ∧ ∀ a : V, d.move a X = (a ⬝ᵥ z) • X := by
  let T := powered z u
  let x : third t := ⟨powered z T,powered_mem (show powered z u ∈ t.pool from h)⟩
  let y : fourth t := ⟨powered z x.val,powered_mem x.property⟩
  have k : d.rise x = y := by
    apply d.contraction_ranks.2.1.1
    rw [show contract (third t) r.y (d.rise x) = x from d.unit x]
    apply Subtype.ext
    change x.val = powered z x.val r.y
    rw [powered_at,e,one_smul]
  refine ⟨x,?_,fun a => ?_⟩
  · intro b
    have l : powered z (powered z u) r.y r.y = 0 :=
      LinearMap.congr_fun (LinearMap.congr_fun (congrArg Subtype.val b) r.y) r.y
    rw [powered_at,e,one_smul,powered_at,e,one_smul] at l
    exact n l
  change contract (third t) a (d.rise x) = _
  rw [k]
  exact Subtype.ext (powered_at z x.val a)

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.pure_weight
