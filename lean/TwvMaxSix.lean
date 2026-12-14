import TwvClearLeft

/-! # At most six independent words vanishing in the projected outputs -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


namespace Saving
variable {x y : V} (g : Saving r x y)

include g in
theorem max_six (cov : r.Covered) (two : r.I.card = 2)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (f : Y →ₗ[ℂ] Words 40) (sep : ∀ y, (∀ i ∉ r.I, f y i = 0) → y = 0)
    (sm : finrank ℂ Y ≤ 8)
    (h : ∀ M ∈ firstSlot r, ∀ u, raw r.F M (f u) ∈ columnsIn (ray x ⊔ ray y)) :
    finrank ℂ Y ≤ 6 := by
  obtain ⟨L,J,id,off⟩ := matrix_kernel_section (ray x ⊔ ray y) (k := 2)
    (by rw [g.plane_dim])
  obtain ⟨S,Q,d,c,z,v⟩ := clear_right f sep
  obtain ⟨T,P,e,b,w,u⟩ := g.clear_left cov (c.le.trans sm) L J id off
  have p (A B) : L * raw r.F (P A) (Q B) = A.transpose * B := by
    obtain ⟨l,a⟩ := v B
    rw [a,map_add,raw_right,Matrix.mul_add,← Matrix.mul_assoc,(u A).2,
      annihilate_columns _ L off _ (h _ (u A).1 l),add_zero]
  have t := projected_formula L P Q p (T ∪ (S ∪ r.I)) (by
    intro i m
    rcases Finset.mem_union.mp m with m|m
    · exact Or.inl (w i m)
    rcases Finset.mem_union.mp m with m|m
    · exact Or.inr (z i m)
    left
    intro A
    obtain ⟨a,d⟩ := first_iff.mp (u A).1
    exact cov _ a d i (r.silent i m))
  rw [Finset.card_union_of_disjoint e,Finset.card_union_of_disjoint d,two,c] at t
  omega

end Saving

end Rank41.Twv

#print axioms Rank41.Twv.Saving.max_six
