import TenGenerators

/-! # The first two equations have nonzero polynomial determinant -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


theorem common_direction {a b : binary 1}
    (ind : ∀ c : ℂ, b ≠ c • a) (rev : ∀ c : ℂ, a ≠ c • b)
    (h : minor a.val b.val = 0) :
    ∃ s : Two, s ≠ 0 ∧ a ∈ LinearMap.range (direction s) ∧
      b ∈ LinearMap.range (direction s) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := line_onto a
  obtain ⟨⟨x,y⟩,rfl⟩ := line_onto b
  by_cases n : u = 0
  · by_cases m : x = 0
    · refine ⟨(0,1),by simp,⟨v,?_⟩,⟨y,?_⟩⟩ <;> simp [direction,n,m]
    have k : minor (lineForms (x,y)).val (lineForms (u,v)).val = 0 := by
      rw [minor] at h ⊢
      linear_combination -h
    obtain ⟨c,q,l⟩ := minor_zero_left m k rev
    refine ⟨(1,c),by simp,⟨u,?_⟩,⟨x,?_⟩⟩ <;> simp [direction,q,l]
  obtain ⟨c,q,l⟩ := minor_zero_left n h ind
  refine ⟨(1,c),by simp,⟨u,?_⟩,⟨x,?_⟩⟩ <;> simp [direction,q,l]

theorem Chart.free (d : Chart t) {a b : binary 1} (p : PairBasis d.lines a b) :
    minor a.val b.val ≠ 0 := by
  intro h
  obtain ⟨s,n,u,v⟩ := common_direction p.independent p.reverse h
  exact d.no_direction n (p.contained u v)

end Rank41.Ten

#print axioms Rank41.Ten.Chart.free
