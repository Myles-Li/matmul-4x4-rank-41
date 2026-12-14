import SixPoints

/-! # Four distinct row directions separate vectors -/

noncomputable section
namespace Rank41.Radial.Six
open Module Matrix Rank41.Incidence

open Pencil Restriction
variable {n : ℕ} {r s : Radial n} {a : Fin 6 → V} (p : r.Six a)

include p


theorem head (i : Fin 6) : a i ⬝ᵥ p.frame 0 ≠ 0 := by
  intro h
  have k : a i ⬝ᵥ p.frame 1 = 0 := by rw [p.law i _ _ p.chain.e0,h,mul_zero]
  have b : a i ⬝ᵥ p.frame 2 = 0 := by rw [p.law i _ _ p.chain.e1,k,mul_zero]
  have c : a i ⬝ᵥ p.frame 3 = 0 := by rw [p.law i _ _ p.chain.e2,b,mul_zero]
  have l := p.chain.whole (perp (a i)) h k b c
  have x := perp_dim (p.nz i)
  rw [l,finrank_top,dimV] at x
  contradiction

theorem cubic (i j k : Fin 6) : ∃ x : V, ∀ m : Fin 6,
    a m ⬝ᵥ x = (p.t m - p.t i) * (p.t m - p.t j) * (p.t m - p.t k) * (a m ⬝ᵥ p.frame 0) := by
  refine ⟨p.frame 3 - (p.t i + p.t j + p.t k) • p.frame 2 +
    (p.t i * p.t j + p.t i * p.t k + p.t j * p.t k) • p.frame 1 -
    (p.t i * p.t j * p.t k) • p.frame 0,?_⟩
  intro m
  simp only [dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,
    p.law m _ _ p.chain.e2,p.law m _ _ p.chain.e1,p.law m _ _ p.chain.e0]
  ring

theorem isolate {i j k l : Fin 6} (d : l ≠ i) (e : l ≠ j) (f : l ≠ k) :
    ∃ x : V, a i ⬝ᵥ x = 0 ∧ a j ⬝ᵥ x = 0 ∧ a k ⬝ᵥ x = 0 ∧ a l ⬝ᵥ x ≠ 0 := by
  obtain ⟨x,h⟩ := p.cubic i j k
  refine ⟨x,by simp [h],by simp [h],by simp [h],?_⟩
  rw [h]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (p.distinct.ne d))
    (sub_ne_zero.mpr (p.distinct.ne e))) (sub_ne_zero.mpr (p.distinct.ne f))) (p.head l)

theorem four_zero {i j k l : Fin 6}
    (ij : j ≠ i) (ik : k ≠ i) (jk : k ≠ j) (il : l ≠ i) (jl : l ≠ j) (kl : l ≠ k)
    {x : V} (hi : a i ⬝ᵥ x = 0) (hj : a j ⬝ᵥ x = 0) (hk : a k ⬝ᵥ x = 0)
    (hl : a l ⬝ᵥ x = 0) : x = 0 := by
  let U := perp (a i)
  let W := U ⊓ perp (a j)
  let R := W ⊓ perp (a k)
  let S := R ⊓ perp (a l)
  obtain ⟨u,ui,_,_,uj⟩ := p.isolate ij ij ij
  obtain ⟨w,wi,wj,_,wk⟩ := p.isolate ik jk jk
  obtain ⟨v,vi,vj,vk,vl⟩ := p.isolate il jl kl
  have h : W < U := lt_of_le_of_ne inf_le_left (fun e => uj (e.ge (show u ∈ U from ui)).2)
  have g : R < W := lt_of_le_of_ne inf_le_left (fun e => wk (e.ge (show w ∈ W from ⟨wi,wj⟩)).2)
  have b : S < R := lt_of_le_of_ne inf_le_left (fun e => vl (e.ge (show v ∈ R from ⟨⟨vi,vj⟩,vk⟩)).2)
  have d : finrank ℂ S = 0 := (show ∀ u w r s : ℕ, u = 3 → w < u → r < w → s < r → s = 0
    by intros; omega) _ _ _ _ (perp_dim (p.nz i)) (Submodule.finrank_lt_finrank_of_lt h)
      (Submodule.finrank_lt_finrank_of_lt g) (Submodule.finrank_lt_finrank_of_lt b)
  have m : x ∈ S := ⟨⟨⟨hi,hj⟩,hk⟩,hl⟩
  rwa [Submodule.finrank_eq_zero.mp d,Submodule.mem_bot] at m

end Rank41.Radial.Six

#print axioms Rank41.Radial.Six.four_zero
