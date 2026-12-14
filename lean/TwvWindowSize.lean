import TwvWindow

/-! # Obtaining between five and seven independent evaluations -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


variable {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

theorem find_window (R : Mat4 →ₗ[ℂ] V →ₗ[ℂ] E) (small : finrank ℂ E ≤ 3)
    (n : finrank ℂ (firstSlot r ⊓ LinearMap.ker R : Submodule ℂ Mat4) ≤ 9)
    (D : Submodule ℂ V) (hi : 7 ≤ finrank ℂ (dark r R D)) :
    ∃ U, 7 ≤ finrank ℂ (dark r R U) ∧ finrank ℂ (dark r R U) ≤ 9 := by
  by_cases l : finrank ℂ (dark r R D) ≤ 9
  · exact ⟨D,hi,l⟩
  obtain ⟨M,m,b,v⟩ : ∃ M ∈ dark r R D, ∃ b, R M b ≠ 0 := by
    by_contra! h
    have u : dark r R D ≤ firstSlot r ⊓ LinearMap.ker R :=
      fun M m => ⟨m.1,LinearMap.mem_ker.mpr (LinearMap.ext (h M m))⟩
    exact l ((Submodule.finrank_mono u).trans n)
  have lt : dark r R (D ⊔ ray b) < dark r R D := by
    rw [dark_next]
    exact lt_of_le_of_ne inf_le_left (fun z => v ((inf_eq_left.mp z) m))
  have drop := Submodule.finrank_lt_finrank_of_lt lt
  have count := balance (dark r R D) ((LinearMap.applyₗ b).comp R)
  rw [← dark_next] at count
  have low : 7 ≤ finrank ℂ (dark r R (D ⊔ ray b)) :=
    (show ∀ a b d : ℕ, a+b=d → a≤3 → ¬d≤9 → 7≤b by intros; omega)
      _ _ _ count ((Submodule.finrank_le _).trans small) l
  exact find_window R small n (D ⊔ ray b) low
termination_by finrank ℂ (dark r R D)
decreasing_by exact drop

theorem select_window (R : Mat4 →ₗ[ℂ] V →ₗ[ℂ] E) (small : finrank ℂ E ≤ 3)
    (n : finrank ℂ (firstSlot r ⊓ LinearMap.ker R : Submodule ℂ Mat4) ≤ 9) :
    ∃ U, 7 ≤ finrank ℂ (dark r R U) ∧ finrank ℂ (dark r R U) ≤ 9 := by
  apply find_window R small n ⊥
  have e : dark r R ⊥ = firstSlot r := by
    ext M
    simp [dark_iff]
  rw [e,first_dim]
  decide

end Rank41.Twv

#print axioms Rank41.Twv.select_window
