import VerticalSupport

/-! # The invisible subspace is a line -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

theorem one (p : d.Intact) : finrank ℂ v.invisible = 1 := by
  have k : LinearMap.range (FrameSum.projection t v.invisible) ≤ classes r v.flat := by
    rintro _ ⟨C,rfl⟩
    rw [FrameSum.projection,LinearMap.comp_apply,FrameSum.projected,LinearMap.comp_apply,
      FrameSum.total,LinearMap.sum_apply,map_sum]
    apply Submodule.sum_mem
    intro i _
    exact v.base_class p (C (Seven.axis i)).property _
  have m := (Submodule.finrank_mono k).trans v.six_classes
  exact (show ∀ a b : ℕ, b ≤ 6 → 7*a ≤ 2*b → 2 ≤ a+1 → a = 1 by
    intros;omega) _ _ m (FrameSum.class_count t v.invisible) (v.two.trans (v.leftover p))

theorem visible (p : d.Intact) : ∃ u ∈ v.space, ∃ M ∈ v.input, v.residual u M ≠ 0 := by
  by_contra! h
  have k : v.space ≤ v.invisible := fun _ a => v.invisible_iff.mpr ⟨a,h _ a⟩
  have e := v.two.trans (Submodule.finrank_mono k)
  rw [v.one p] at e
  contradiction

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.one
#print axioms Rank41.Ten.Vertical.visible
