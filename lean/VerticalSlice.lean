import VerticalWeights

/-! # Every nine-space on three inner coordinates meets each radial direction -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


theorem meet_column {W : Submodule ℂ Mat4} {z b : V} (n : z ≠ 0)
    (k : ∀ M ∈ W, M *ᵥ z = 0) (a : 9 ≤ finrank ℂ W)
    (m : b ∈ perp z) (h : b ≠ 0) : ∃ u, u ≠ 0 ∧ vecMulVec u b ∈ W := by
  have p : W ≤ rowsIn (perp z) := by
    intro M l v
    change z ⬝ᵥ vecMul v M = 0
    rw [dotProduct_comm,← dotProduct_mulVec,k M l,dotProduct_zero]
  have q : LinearMap.range (colOuter b) ≤ rowsIn (perp z) := by
    rintro _ ⟨u,rfl⟩
    exact outer_rows u m
  have i : Function.Injective (colOuter b) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    exact (vecMulVec_eq_zero.mp e).resolve_right h
  have l := row_ceiling (perp z)
  rw [perp_dim n] at l
  obtain ⟨_,u,⟨x,rfl⟩,v⟩ := cross_nonzero p q (by
    rw [LinearMap.finrank_range_of_inj i,dimV]
    exact l.trans_lt ((by decide : 4*3 < 9+4).trans_le (Nat.add_le_add_right a 4)))
  exact ⟨x,fun e => v (by rw [e,map_zero]),u⟩

namespace Vertical
variable (v : Vertical d)

theorem recover_form {u j : V} (n : j ≠ 0)
    (h : ∀ i ∉ r.I, r.F.right i (vecMulVec v.z j) ≠ 0 → v.form i u = 0) : u = 0 := by
  have a : send r.F (v.lift u) (vecMulVec v.z j) = 0 := by
    funext i
    rw [send_apply]
    by_cases k : i ∈ r.I
    · have p := first_iff.mp (v.lift_mem u)
      rw [t.cov _ p.1 p.2 i (r.silent _ k),zero_mul];rfl
    by_cases e : r.F.right i (vecMulVec v.z j) = 0
    · rw [e,mul_zero];rfl
    rw [show r.F.left i (v.lift u) = 0 from h i k e,zero_mul];rfl
  have q := recover r.F r.correct (v.lift u) (vecMulVec v.z j)
  rw [a,map_zero,mul_vecMulVec,v.lift_at,eq_comm,vecMulVec_eq_zero] at q
  exact q.resolve_right n

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.meet_column
#print axioms Rank41.Ten.Vertical.recover_form
