import TwvCollapse
import TwvSingle

/-! # Isolating the nondegenerate projection at maximum residual rank -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

theorem no_null (size : n ≤ 40) (two : r.I.card = 2) (s : ¬ r.HasPair)
    (e : Eligible (entries r.A) (entries r.N)) (w : Wide r.F r.y)
    (h : NoColumn r) (k : finrank ℂ (LinearMap.ker t.res) = 2) :
    t.nullRows = ⊥ := by
  by_contra bad
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bad
  have st : ¬ t.Stable := fun st => t.no_band size two s e w st k
  obtain ⟨z,nz,l⟩ := t.collapse two s w k st nu hu
  exact t.single_obstruction h nz nu ((t.null_iff _).mp hu) l

theorem min_flat (s : ¬ r.HasPair) (p : 0 < finrank ℂ r.pairSpace) :
    2 ≤ finrank ℂ (LinearMap.ker t.res) := by
  rw [← t.flat_eq]
  exact t.flat_two s p

theorem null_inj (h : t.nullRows = ⊥) {u : r.pairSpace}
    (e : ∀ c, t.res (t.A c u) = 0) : u = 0 := by
  have hc := (t.null_iff u).mpr e
  rwa [h,Submodule.mem_bot] at hc

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.no_null
#print axioms Rank41.Twv.Frame.min_flat
#print axioms Rank41.Twv.Frame.null_inj
