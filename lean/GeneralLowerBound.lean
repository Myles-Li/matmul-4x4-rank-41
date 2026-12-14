import OMAStatements.S_aist_rank_4x4_matrix_multiplication_char0
import Mathlib

/- All results below use the catalogue definition itself. -/
namespace OMA.S_aist_rank_4x4_matrix_multiplication_char0

namespace GeneralLowerBound

private def pad {n : ℕ} (a : Fin n → Fin 4 → Fin 4 → ℚ) :
    Fin (n + 1) → Fin 4 → Fin 4 → ℚ :=
  Fin.cases (fun _ _ => 0) a

theorem pad_one {n : ℕ} (h : HasRankDecomposition n) :
    HasRankDecomposition (n + 1) := by
  obtain ⟨a, b, c, habc⟩ := h
  refine ⟨pad a, pad b, pad c, ?_⟩
  intro A B i k
  rw [Fin.sum_univ_succ]
  simpa [pad] using habc A B i k

theorem pad_to {n m : ℕ} (hnm : n ≤ m) (h : HasRankDecomposition n) :
    HasRankDecomposition m := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact pad_one ih

/-- The exact rational lower-bound target, including all shorter tables. -/
theorem forty_iff_no_length_39 :
    (∀ R, HasRankDecomposition R → 40 ≤ R) ↔ ¬ HasRankDecomposition 39 := by
  constructor
  · intro h h39
    have := h 39 h39
    omega
  · intro h R hR
    by_contra hlt
    exact h (pad_to (by omega) hR)

end GeneralLowerBound
end OMA.S_aist_rank_4x4_matrix_multiplication_char0
