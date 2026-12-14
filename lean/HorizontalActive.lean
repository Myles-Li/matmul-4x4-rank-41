import HorizontalTight

/-! # The active labels in the equality case lie on a plane -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


variable {F : Square ℂ (Fin 40)} {s : Finset (Fin 40)}

theorem read_plane {a : LabelRead} (h : ∀ M ∈ vanishOn D, a M = 0) :
    rowSpace (entries a) ≤ D := by
  intro w u
  rw [← ann_ann D]
  exact ann_iff.mpr fun v k => (row_annihilator _ _).mp u v (read_vanish h k)

theorem restricted_pool {ι : Type} [Fintype ι] {G : Square ℂ ι} (c : CorrectOn G W) :
    carrier (W.map trMat) ≤ pool G := by
  apply carrier_le
  rintro _ ⟨M,h,rfl⟩ a
  change M.transpose *ᵥ a ∈ pool G
  rw [mulVec_transpose]
  exact pool_contains _ _ c h a

theorem eight (h : Correct F) (z : W ≤ freeInputs F sᶜ) (u : s.card ≤ 16)
    (c : CorrectOn (retain F s) W) (m : finrank ℂ D = 2) (l : W ≤ columnsIn D)
    (t : 3 ≤ finrank ℂ (carrier (W.map trMat)))
    {x y : V} (p : Restriction.Point (retain F s) D W x y) : False := by
  classical
  have a : 12 ≤ rk (out (retain F s)) :=
    (Nat.mul_le_mul_left 4 (t.trans (Submodule.finrank_mono (restricted_pool c)))).trans
      (output_floor _)
  let I := Finset.univ.filter fun i => ∃ A ∈ W, F.right i A ≠ 0
  have n : I.card ≤ 8 := by
    apply plane_cap F D h (by decide) I m
    intro i e
    obtain ⟨A,k,q⟩ := (Finset.mem_filter.mp e).2
    have j : i ∈ s := by by_contra j;exact q (z k i (Finset.mem_compl.mpr j))
    apply read_plane (a := F.left i)
    intro M v
    exact (mul_eq_zero.mp (show F.left i M * F.right i A = 0 from
      congrFun (kills p c m a (by rw [Fintype.card_coe];exact u) l v k) ⟨i,j⟩)).resolve_right q
  have g : CorrectOn (retain F I) W := by
    intro A k M
    apply retain_eval _ h
    exact fun i e => Or.inr (by_contradiction fun q =>
      e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,A,k,q⟩))
  have b := (Nat.mul_le_mul_left 4 (t.trans (Submodule.finrank_mono (restricted_pool g)))).trans
    ((output_floor _).trans (output_ceiling _))
  rw [Fintype.card_coe] at b
  omega

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.eight
