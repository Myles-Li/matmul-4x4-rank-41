import TwoRows
import NormalPlane

/-! # When exchange forces a scalar endomorphism -/

noncomputable section
namespace Rank41.Motion
open Module Matrix Rank41.Incidence

open Filter


open Pencil

theorem scalar_of_exchange (A R : T →ₗ[ℂ] V) (S : T → V) (hr : 2 ≤ rk R)
    (ex : ∀ u v, vecMulVec v.1 (S u) + vecMulVec (A u) (R v) =
      vecMulVec u.1 (S v) + vecMulVec (A v) (R u)) :
    ∃ t : ℂ, ∀ u, A u = t • u.1 := by
  by_contra h
  have big : 2 ≤ rk head := by
    rw [rk,LinearMap.range_eq_top.mpr (show Function.Surjective head from
      fun x => ⟨(x,0,0),rfl⟩),finrank_top,dimV]
    decide
  obtain ⟨u,d,e,p⟩ := independent_high head A big (not_exists.mp h)
  have vtest (v : T) (f : V) :
      (f ⬝ᵥ v.1) • S u + (f ⬝ᵥ A u) • R v =
        (f ⬝ᵥ u.1) • S v + (f ⬝ᵥ A v) • R u := by
    have q := congrArg (vecMul f) (ex u v)
    simpa only [vecMul_add,vecMul_vecMulVec] using q
  have z : ∃ a : V, a ∉ ray u.1 ⊔ ray (A u) := by
    by_contra! bad
    have l : (⊤ : Submodule ℂ V) ≤ ray u.1 ⊔ ray (A u) := fun a _ => bad a
    have m := (Submodule.finrank_mono l).trans (dim_plane _ _)
    rw [finrank_top,dimV] at m
    contradiction
  obtain ⟨a,ha⟩ := z
  obtain ⟨f,nf,m⟩ := separate_vec ha
  have s : S u ∈ ray (R u) := by
    have eq := vtest (a,0,0) f
    dsimp only at eq
    rw [dotProduct_comm f a,dotProduct_comm f (A u),m _ (Submodule.mem_sup_right (in_ray _)),
      dotProduct_comm f u.1,m _ (Submodule.mem_sup_left (in_ray _)),
      zero_smul,zero_smul,add_zero,zero_add] at eq
    apply ((ray (R u)).smul_mem_iff nf).mp
    rw [eq]
    exact Submodule.smul_mem _ _ (in_ray _)
  have sub : LinearMap.range R ≤ ray (R u) := by
    rintro _ ⟨v,rfl⟩
    have eq := vtest v e
    rw [show e ⬝ᵥ u.1 = 0 from p.ae,p.ne,one_smul,zero_smul,zero_add] at eq
    apply ((ray (R u)).add_mem_iff_right ((ray _).smul_mem (e ⬝ᵥ v.1) s)).mp
    rw [eq]
    exact Submodule.smul_mem _ _ (in_ray _)
  exact Nat.not_le_of_lt hr ((Submodule.finrank_mono sub).trans (dim_ray _))

end Rank41.Motion

#print axioms Rank41.Motion.scalar_of_exchange
