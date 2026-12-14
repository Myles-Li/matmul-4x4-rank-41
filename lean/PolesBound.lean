import PolesSaving
import SelectedChart

/-! # The paired space costs at least its dimension in row directions -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {r : Radial 40}


open Pencil Restriction

/-- Under the generic chart conditions, the actual span of paired rows already
has dimension at least that of the paired space. -/
theorem actual_le (o : r.Selected) (p : ¬r.HasPair) (sm : finrank ℂ r.simult = 12)
    (h : initial r.F r.y) (away : Outside (walls r.F) r.y) :
    finrank ℂ r.pairSpace ≤ finrank ℂ (actual r) := by
  by_contra! large
  obtain ⟨f,fo⟩ := new_family o.strong.cov sm (by decide) p large h away
  apply f.four_needed o.two o.eligible fo
  intro s four t
  obtain ⟨q⟩ := quad_exists f (f.surj o.two o.eligible fo) o.eligible four t
  exact q.payment

/-- In particular, the paired space has dimension at most the ambient row budget. -/
theorem pair_le (o : r.Selected) (p : ¬r.HasPair) (sm : finrank ℂ r.simult = 12)
    (h : initial r.F r.y) (away : Outside (walls r.F) r.y) :
    finrank ℂ r.pairSpace ≤ finrank ℂ r.E :=
  (actual_le o p sm h away).trans (Submodule.finrank_le (actual r))

end Rank41.Poles

#print axioms Rank41.Poles.selectable
#print axioms Rank41.Poles.actual_le
#print axioms Rank41.Poles.pair_le

