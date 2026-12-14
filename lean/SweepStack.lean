import SweepThrough

/-! # The residual word is a contraction along the matrix rows -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


theorem stack_rows (M : Mat4) (T : Tensor 40) :
    stack M T = ∑ i, (T (vecMul (Seven.axis i) M)).1 (Seven.axis i) := by
  calc
    _ = ∑ j, ∑ i, M i j • (T (Seven.axis j)).1 (Seven.axis i) := by
      apply Finset.sum_congr rfl
      intro j _
      change (T (Seven.axis j)).1 (M *ᵥ Seven.axis j) = _
      conv_lhs => rw [← coord_sum (M *ᵥ Seven.axis j),map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul]
      simp [Seven.axis,mulVec]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      conv_rhs =>
        rw [← coord_sum (vecMul (Seven.axis i) M),map_sum,Prod.fst_sum,LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,Prod.smul_fst,LinearMap.smul_apply]
      simp [Seven.axis,vecMul]

theorem no_stack {M : Mat4} {T : Tensor 40} (h : ∀ u, T (vecMul u M) = 0) :
    stack M T = 0 := by
  rw [stack_rows]
  exact Finset.sum_eq_zero fun i _ => by rw [h];rfl

theorem word_eq {M : Mat4} {T : Tensor 40} {w : Words 40} (k : M ∈ firstSlot r)
    (p : Carries r.F r.i r.j T w) (h : ∀ u, T (vecMul u M) = 0) :
    Twv.diag r.F M w = Slc.record r.F r.i r.j (blocks r.F M T) := by
  rw [p M (first_iff.mp k),no_stack h,add_zero];rfl

theorem word_kills {M N : Mat4} {T : Tensor 40} {w : Words 40} (k : M ∈ firstSlot r)
    (p : Carries r.F r.i r.j T w) (h : ∀ u, T (vecMul u M) = 0)
    (l : N ∈ firstSlot r) (z : Twv.diag r.F N w = 0) : N * blocks r.F M T = 0 := by
  rw [← recover _ r.correct,← Slc.diag_record (first_iff.mp l),← word_eq k p h,
    Slc.commute,z,map_zero,map_zero]

end Rank41.Ten

#print axioms Rank41.Ten.stack_rows
#print axioms Rank41.Ten.word_kills
