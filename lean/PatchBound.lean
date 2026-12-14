import PatchSpan

/-! # At least thirty-four active positions in a one-anchor extension -/

noncomputable section
namespace Rank41.Three
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Restriction Pencil Filter Topology


variable {n : ℕ} {F : Square ℂ (Fin n)} {i j : Fin n} {I : Finset (Fin n)} {β k : V}
    {x y d e c : V}

theorem Patch.bound (p : Patch F I β k) (m : n < 64) : I.card + 35 ≤ n := by
  obtain ⟨i,j,x,y,d,e,c,t⟩ := p.placed m
  obtain ⟨a,q,pa⟩ := Pure.choose t.frame
  obtain ⟨v,hv⟩ := normalized_dot t.frame.right_ne
  let r : Radial n := ⟨F,p.correct,i,j,x,y,d,e,c,general p t,a,q,pa,v,hv,fills p t⟩
  have b := r.active_thirty_four t.good.openR (available p t)
  have l : I < r.I := by
    apply lt_of_le_of_ne
    · intro w hw
      exact (mem_zeros _ w).mpr (p.off w hw _ (outer_columns t.inside y))
    intro h
    exact t.first (h.ge ((mem_zeros _ i).mpr t.frame.ax))
  have q := Finset.card_lt_card l
  omega

end Rank41.Three

#print axioms Rank41.Three.Patch.bound
