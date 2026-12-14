import MinorFamily
import FinalChart

/-! # Exclusion of the physical multiplier alternative -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter


open Poles Extn Pencil Restriction
variable {r s : Radial 40}

theorem no_physical (a : r.FinalChart s) (sm : finrank ℂ r.simult ≤ 13)
    (more : finrank ℂ r.E < finrank ℂ r.pairSpace) (o : Outside (Minor.walls r.F) r.y) :
    ¬ Physical r := by
  intro ph
  have large := (Submodule.finrank_le (actual r)).trans_lt more
  let J := {i : Guard 40 // guards r.F i ≠ ⊤}
  obtain ⟨f,k⟩ := family a.front.cov sm a.no large a.slots.1
    (fun i : J => guards r.F i.val) (fun i => can_avoid a.walls i.val i.property) o ph
  have fo : RowsOpen r.F f.z := fun i m => by_contradiction fun e => k ⟨i,e⟩ m
  apply f.four_needed a.chosen.two a.chosen.eligible fo
  intro t four u
  obtain ⟨q⟩ := quad_exists f (f.surj a.chosen.two a.chosen.eligible fo) a.chosen.eligible four u
  exact q.payment

theorem faithful (a : r.FinalChart s) (sm : finrank ℂ r.simult ≤ 13)
    (more : finrank ℂ r.E < finrank ℂ r.pairSpace) (o : Outside (Minor.walls r.F) r.y) :
    ∃ b, ∀ u ∈ r.onPlane b, r.family b u = 0 → u = 0 := by
  have h := no_physical a sm more o
  unfold Physical at h
  push Not at h
  obtain ⟨b,q⟩ := h
  exact ⟨b,fun u hu k => by_contradiction fun n => q u hu n k⟩

end Rank41.Minor

#print axioms Rank41.Minor.faithful
