import SevenLines

/-! # Images of first-order differences -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y} {v : V}

namespace Rows
variable (w : Rows r m)

def First (v : V) := ∀ i, w.image.map (m.delta v i) ≤ single (m := m) v

theorem First.small (t : w.First v) (i : Fin 4) :
    finrank ℂ (w.image.map (m.delta v i)) ≤ 1 := by
  let h := w.shift (m.step_central v i)
  have eq : h.image = w.image.map (m.delta v i) := w.shifted _
  rw [← eq]
  exact h.single_rank v (eq.le.trans (t i))

theorem First.pair (t : w.First v) (i j : Fin 4) :
    finrank ℂ (w.image.map (m.delta v i + m.delta v j)) ≤ 1 := by
  let D := m.stepAt v i + m.stepAt v j
  have d : m.Central D := by
    intro k x
    unfold D
    rw [LinearMap.add_apply,LinearMap.add_apply,m.step_central v i,m.step_central v j,map_add]
  have e : D.lcomp ℂ V = m.delta v i + m.delta v j := by
    apply LinearMap.ext
    intro g
    apply LinearMap.ext
    intro x
    change g (m.stepAt v i x + m.stepAt v j x) = g (m.stepAt v i x) + g (m.stepAt v j x)
    rw [map_add]
  rw [← e,← w.shifted d]
  apply (w.shift d).single_rank v
  rw [w.shifted d,e]
  rintro _ ⟨g,a,rfl⟩
  exact (single (m := m) v).add_mem (t i ⟨g,a,rfl⟩) (t j ⟨g,a,rfl⟩)

theorem First.in_fiber (t : w.First v) (i : Fin 4) :
    w.image.map (m.delta v i) ≤ w.fiber v := by
  rintro _ ⟨g,a,rfl⟩
  exact ⟨w.delta_mem _ _ a,t i ⟨_,a,rfl⟩⟩

end Rows

end Rank41.Seven

#print axioms Rank41.Seven.Rows.First.pair
#print axioms Rank41.Seven.Rows.First.in_fiber
