import TwvDoubleRows
import TwvMaxSix

/-! # The stable case has exactly three coefficient rows -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


namespace Frame
variable (t : Frame r)

theorem three_unmodified (g : r.Strong) (two : r.I.card = 2)
    (d : finrank ℂ r.pairSpace ≤ 4) : finrank ℂ t.nullRows ≤ 3 := by
  obtain ⟨x,y,h⟩ := saving_exists g
  let : AddCommGroup t.nullRows := Module.addCommMonoidToAddCommGroup ℂ
  have sm := t.nullRows.finrank_le.trans d
  have k : finrank ℂ (t.nullRows × t.nullRows) ≤ 8 := by
    rw [finrank_prod]; omega
  have a := h.max_six g.cov two (Y := t.nullRows × t.nullRows) (t.doubles x y) (t.double_inj h) k (by
    intro M m u
    change raw r.F M (t.doubles x y u) ∈ _
    rw [t.doubles_eq x y m]
    exact Submodule.add_mem _ (outer_columns (Submodule.mem_sup_left (in_ray x)) _)
      (outer_columns (Submodule.mem_sup_right (in_ray y)) _))
  rw [finrank_prod] at a
  omega

theorem stable_three (g : r.Strong) (two : r.I.card = 2) (d : finrank ℂ r.pairSpace ≤ 4)
    (l : 3 ≤ finrank ℂ (LinearMap.ker t.res)) (s : t.Stable) :
    finrank ℂ (LinearMap.ker t.res) = 3 := by
  have h := t.three_unmodified g two d
  rw [(t.stable_null two (t.stable_iff.mp s)).1] at h
  exact le_antisymm h l

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.stable_three
