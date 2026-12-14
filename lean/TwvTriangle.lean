import TwvSignal

/-! # A dimension bound for symmetric maps on a proper support -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


open Pencil

def triangle : ℕ → ℕ
  | 0 => 0
  | n+1 => triangle n + (n+1)

theorem symmetric_dim (A : Submodule ℂ (End ℂ V)) (H : Submodule ℂ V)
    (h : ∀ C ∈ A, Sym C) (p : ∀ C ∈ A, ∀ x, C x ∈ H)
    (k : ℕ) (d : finrank ℂ H ≤ k) : finrank ℂ A ≤ triangle k := by
  induction k generalizing A H with
  | zero =>
    have e : H = ⊥ := by
      by_contra n
      exact Nat.not_lt_of_le d (positive_sub n)
    have f : A = ⊥ := by
      apply bot_unique
      intro C m
      rw [Submodule.mem_bot]
      apply LinearMap.ext
      intro c
      have l := p C m c
      rwa [e,Submodule.mem_bot] at l
    rw [f,finrank_bot]
    exact Nat.zero_le _
  | succ k ih =>
    by_cases z : H = ⊥
    · have r := ih A H h p (by rw [z,finrank_bot]; omega)
      rw [triangle]
      omega
    obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
    obtain ⟨x,hx⟩ := normalized_dot nu
    let f : End ℂ V →ₗ[ℂ] V := LinearMap.applyₗ x
    let B := (A ⊓ LinearMap.ker f : Submodule ℂ (End ℂ V))
    let J := (H ⊓ perp x : Submodule ℂ V)
    have lt : J < H := lt_of_le_of_ne inf_le_left (fun e => by
      have k : u ∈ J := by rw [e]; exact hu
      have l : x ⬝ᵥ u = 0 := k.2
      rw [dotProduct_comm,hx] at l
      exact one_ne_zero l)
    have dim := Submodule.finrank_lt_finrank_of_lt lt
    have low := ih B J (fun C m => h _ m.1) (by
      intro C m y
      refine ⟨p _ m.1 y,?_⟩
      change x ⬝ᵥ C y = 0
      rw [h _ m.1,show C x = 0 from m.2,dotProduct_zero]) (by omega)
    have le : A.map f ≤ H := by
      rintro _ ⟨C,m,rfl⟩
      exact p _ m _
    have b := balance A f
    have l := Submodule.finrank_mono le
    change finrank ℂ (A.map f) + finrank ℂ B = _ at b
    rw [triangle]
    omega

end Rank41.Twv

#print axioms Rank41.Twv.symmetric_dim
