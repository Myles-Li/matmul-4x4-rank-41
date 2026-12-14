import RankControl

/-! # A trace test for a commutator of rank one -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence
variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]


variable {A B : End ℂ X} {z : X} {ℓ : X →ₗ[ℂ] ℂ}

omit [FiniteDimensional ℂ X] in
theorem move_power (e : A * B - B * A = ℓ.smulRight z)
    {m : ℕ} (kill : ∀ i < m, ∀ j : ℕ, ℓ ((A ^ i) ((B ^ j) z)) = 0)
    (k : ℕ) (hk : k ≤ m) (j : ℕ) :
    (B ^ j) ((A ^ k) z) = (A ^ k) ((B ^ j) z) := by
  have step (l : ℕ) : B ((A ^ k) ((B ^ l) z)) = (A ^ k) (B ((B ^ l) z)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := LinearMap.congr_fun e ((A ^ k) ((B ^ l) z))
      rw [LinearMap.sub_apply,End.mul_apply,End.mul_apply,
        LinearMap.smulRight_apply,kill k (by omega),zero_smul,sub_eq_zero] at h
      rw [pow_succ',End.mul_apply,End.mul_apply,← h,ih (by omega)]
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',End.mul_apply,End.mul_apply,ih,step]

theorem trace_vanish (e : A * B - B * A = ℓ.smulRight z)
    (m j : ℕ) : ℓ ((A ^ m) ((B ^ j) z)) = 0 := by
  induction m using Nat.strong_induction_on generalizing j with
  | h m ih =>
    let τ := LinearMap.trace ℂ X
    let F := fun k : ℕ => τ (((A ^ k * B) * A ^ (m + 1 - k)) * B ^ j)
    let t := ℓ ((A ^ m) ((B ^ j) z))
    have step (k : ℕ) (hk : k ≤ m) : F (k+1) - F k = t := by
      have diff : F (k+1) - F k =
          τ (((A ^ k * (A * B - B * A)) * A ^ (m-k)) * B ^ j) := by
        unfold F
        rw [show m+1-(k+1) = m-k by omega,show m+1-k = m-k+1 by omega,
          pow_succ A k,pow_succ' A (m-k),← map_sub]
        congr 1
        noncomm_ring
      have fact : ((A ^ k * ℓ.smulRight z) * A ^ (m-k)) * B ^ j =
          ((ℓ.comp (A ^ (m-k))).comp (B ^ j)).smulRight ((A ^ k) z) := by
        apply LinearMap.ext
        intro x
        simp only [End.mul_apply,LinearMap.smulRight_apply,
          LinearMap.comp_apply,map_smul]
      rw [diff,e,fact]
      unfold τ t
      rw [LinearMap.trace_smulRight,LinearMap.comp_apply,LinearMap.comp_apply,
        move_power e ih k hk,← End.mul_apply,← pow_add,Nat.sub_add_cancel hk]
    have total (k : ℕ) (hk : k ≤ m + 1) : F k = F 0 + (k : ℂ) * t := by
      induction k with
      | zero => simp
      | succ k ih' =>
        rw [sub_eq_iff_eq_add.mp (step k (by omega)),ih' (by omega),Nat.cast_succ]
        ring
    have same : F (m+1) = F 0 := by
      unfold F τ
      rw [Nat.sub_self,Nat.sub_zero,pow_zero,mul_one,one_mul,
        mul_assoc,← pow_succ',mul_assoc,LinearMap.trace_mul_comm ℂ B,mul_assoc,← pow_succ]
    have result := total (m+1) le_rfl
    rw [same,eq_comm,add_eq_left] at result
    exact (mul_eq_zero.mp result).resolve_left (by exact_mod_cast Nat.succ_ne_zero m)

end Rank41.Twv

#print axioms Rank41.Twv.trace_vanish
