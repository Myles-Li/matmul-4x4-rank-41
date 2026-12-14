import CancelInputs
import PlaneCosts

/-! # Both inequalities for a split of the original labels -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

theorem on_line {T : Submodule ℂ Mat4} (c : CorrectOn F T)
    (d : finrank ℂ D = 1) (l : T ≤ columnsIn D) :
    4 * finrank ℂ T ≤ Fintype.card ι := by
  have t := block_bound D _ T l (pool_contains F _ c)
  rw [d,mul_one] at t
  exact (Nat.mul_le_mul_left _ t).trans ((output_floor F).trans (output_ceiling F))

omit [Fintype ι] in
theorem iso_le (F : Square ℂ ι) (D : Submodule ℂ V) (s : Finset ι) :
    isolated F D s ≤ columnsIn D :=
  fun _ m => ((isolated_iff _ _ _ _).mp m).1

variable [DecidableEq ι]

theorem two_crops (h : Correct F) (D : Submodule ℂ V) (s : Finset ι) :
    ∃ (a b : ℕ) (L : Square ℂ (Fin a)) (R : Square ℂ (Fin b)),
      CorrectOn L (isolated F D s) ∧ CorrectOn R (isolated F.transpose (ann D) sᶜ) ∧
      Inherited F L ∧ Inherited F.transpose R ∧
      a + rk (visible F.transpose (ann D) sᶜ) = sᶜ.card ∧
      b + rk (visible F D s) = s.card := by
  obtain ⟨a,L,l,c,u⟩ := crop h D s
  obtain ⟨b,R,r,t,v⟩ := crop (transpose_correct h) (ann D) sᶜ
  rw [ann_ann,double_flip,compl_compl] at r
  exact ⟨a,b,L,R,c,t,u,v,l,r⟩

theorem split_plane (h : Correct F) (d : finrank ℂ D = 2) (s : Finset ι) :
    ∃ a b : ℕ, Table (finrank ℂ (isolated F D s)) a ∧
      Table (finrank ℂ (isolated F.transpose (ann D) sᶜ)) b ∧
      a + rk (visible F.transpose (ann D) sᶜ) = sᶜ.card ∧
      b + rk (visible F D s) = s.card := by
  obtain ⟨a,b,L,R,c,t,_,_,l,r⟩ := two_crops h D s
  have m := ann_dim D
  have x := (plane_costs c d (iso_le F _ _)).1
  have y := (plane_costs t (show finrank ℂ (ann D) = 2 by omega) (iso_le _ _ _)).1
  rw [Fintype.card_fin] at x y
  exact ⟨a,b,x,y,l,r⟩

end Rank41.Restriction

#print axioms Rank41.Restriction.two_crops
#print axioms Rank41.Restriction.split_plane
