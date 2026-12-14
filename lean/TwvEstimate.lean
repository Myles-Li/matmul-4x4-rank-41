import TwvProjection

/-! # A uniform estimate on the mixed subspace -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial



variable {L : Submodule ℂ Mat4} {C D : Mat4}
variable {k j : ℕ}

theorem step_cost (p : StrongPencil C D)
    (f : 2*k ≤ finrank ℂ (panel L C D) + j)
    (g : k + 4 ≤ finrank ℂ L + j) (R : Submodule ℂ PlaneRows) (x : V) :
    rk ((hit x).domRestrict R) * k ≤
      finrank ℂ (LinearMap.range (probeMix L R C D x)) + j := by
  by_cases h : rk ((hit x).domRestrict R) = 0
  · rw [h,zero_mul]; exact Nat.zero_le _
  have l := active_probe (Nat.pos_of_ne_zero h) L p
  by_cases e : rk ((hit x).domRestrict R) = 1
  · rw [e,one_mul]; omega
  have d : rk ((hit x).domRestrict R) ≤ 2 := by
    apply (Submodule.finrank_le _).trans
    simp [Two,finrank_prod]
  have eq : rk ((hit x).domRestrict R) = 2 := by omega
  have u : Function.Surjective ((hit x).domRestrict R) :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
      (eq.trans (by simp [Two,finrank_prod])))
  rw [eq]
  exact f.trans (Nat.add_le_add (full_probe u L C D) le_rfl)

theorem mixed_cost (p : StrongPencil C D)
    (f : 2*k ≤ finrank ℂ (panel L C D) + j)
    (g : k + 4 ≤ finrank ℂ L + j) (R : Submodule ℂ PlaneRows) :
    finrank ℂ R * k ≤ finrank ℂ (mixed L R C D) + 4*j := by
  suffices h : ∀ m : ℕ, ∀ (H : Submodule ℂ V) (R : Submodule ℂ PlaneRows),
      R ≤ H.prod H → finrank ℂ H ≤ m →
      finrank ℂ R * k ≤ finrank ℂ (mixed L R C D) + m*j from
    h 4 ⊤ R (fun _ _ => ⟨trivial,trivial⟩) (by rw [finrank_top,dimV])
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H B sub d
    by_cases hb : H = ⊥
    · have e : B = ⊥ := by
        apply eq_bot_iff.mpr
        intro u hu
        rw [hb] at sub
        exact Prod.ext (sub hu).1 (sub hu).2
      rw [e,finrank_bot,zero_mul]; exact Nat.zero_le _
    obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    obtain ⟨x,hx⟩ := normalized_dot nz
    let G : Submodule ℂ V := H ⊓ perp x
    have lt : G < H := lt_of_le_of_ne inf_le_left fun e => by
      have t : x ⬝ᵥ z = 0 := ((inf_eq_left.mp e) hz)
      rw [dotProduct_comm,hx] at t
      exact one_ne_zero t
    have sm := (Submodule.finrank_lt_finrank_of_lt lt).trans_le d
    have n : keep B x ≤ G.prod G := by
      intro s hs
      change (s.1 ∈ H ∧ x ⬝ᵥ s.1 = 0) ∧ (s.2 ∈ H ∧ x ⬝ᵥ s.2 = 0)
      exact ⟨⟨(sub hs.1).1,congrArg Prod.fst (show hit x s = 0 from hs.2)⟩,
             ⟨(sub hs.1).2,congrArg Prod.snd (show hit x s = 0 from hs.2)⟩⟩
    have prev := ih _ sm G _ n le_rfl
    have a := step_cost p f g B x
    have b := mixed_drop L B C D x
    have t := Nat.mul_le_mul_right j sm
    rw [Nat.succ_mul] at t
    have eq : rk ((hit x).domRestrict B) + finrank ℂ (keep B x) = finrank ℂ B :=
      restrict_count _ _
    rw [← eq,Nat.add_mul]
    omega

end Rank41.Twv

#print axioms Rank41.Twv.mixed_cost
