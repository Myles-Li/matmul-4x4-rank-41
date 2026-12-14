import VerticalComponent

/-! # Common directions for products vanishing on a hyperplane -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Vertical.Witness
variable {v : Vertical d} (w : v.Witness)


theorem intersection {D E B : Submodule ℂ V} (l : D ≤ B) (k : E ≤ B)
    (h : finrank ℂ B < finrank ℂ D + finrank ℂ E) :
    ∃ a ∈ D, a ∈ E ∧ a ≠ 0 := by
  have z : D ⊓ E ≠ ⊥ := by
    intro e
    have f := Submodule.finrank_sup_add_finrank_inf_eq D E
    rw [e,finrank_bot,add_zero] at f
    exact h.not_ge (f.ge.trans (Submodule.finrank_mono (sup_le l k)))
  obtain ⟨x,g,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  exact ⟨x,g.1,g.2,n⟩

theorem common (p : d.Intact) (b : r.BroadColumns) {B : Submodule ℂ V}
    (h : finrank ℂ B = 3) :
    ∃ Z : Submodule ℂ V, Z ≤ B ∧ 2 ≤ finrank ℂ Z ∧ ∀ i, w.axis i ≤ B → Z ≤ w.axis i := by
  by_cases c : ∃ i, w.axis i ≤ B ∧ finrank ℂ (w.axis i) ≤ 2
  · obtain ⟨i,l,k⟩ := c
    refine ⟨w.axis i,l,w.axis_dim i,fun j e => ?_⟩
    by_cases f : finrank ℂ (w.axis j) ≤ 2
    · obtain ⟨x,m,n,q⟩ := intersection l e (by rw [h];exact lt_of_lt_of_le (by decide : 3 < 2+2) (Nat.add_le_add (w.axis_dim _) (w.axis_dim _)))
      exact w.compare p b k f m n q
    exact l.trans (Submodule.eq_of_le_of_finrank_le e (by rw [h];omega)).ge
  refine ⟨B,le_rfl,by omega,fun i e => ?_⟩
  have k : ¬finrank ℂ (w.axis i) ≤ 2 := fun k => c ⟨i,e,k⟩
  exact (Submodule.eq_of_le_of_finrank_le e (by omega)).ge

theorem vanishing {f : V →ₗ[ℂ] ℂ} {i : Fin 40}
    (h : ∀ a ∈ LinearMap.ker f, w.values a i = 0) :
    w.axis i ≤ LinearMap.ker f ∨ ∀ a, w.values a i = 0 := by
  by_cases k : w.axis i ≤ LinearMap.ker f
  · exact Or.inl k
  obtain ⟨x,u,n⟩ := SetLike.not_le_iff_exists.mp k
  change f x ≠ 0 at n
  refine Or.inr fun a => ?_
  let c := -(f a) / f x
  have e : a + c • x ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker,map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ n,add_neg_cancel]
  exact (w.shift ((w.axis i).smul_mem c u) a).1.symm.trans (h _ e)

end Vertical.Witness
end Rank41.Ten

#print axioms Rank41.Ten.Vertical.Witness.common
#print axioms Rank41.Ten.Vertical.Witness.vanishing
