import VerticalShared

/-! # Two independent value vectors on every nonzero component hyperplane -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Vertical.Witness
variable {v : Vertical d} (w : v.Witness)


theorem not_thin (p : d.Intact) (g : r.BroadColumns) {a b : V}
    (n : w.component b a ≠ 0) : ¬w.thin (LinearMap.ker (w.component b)) := by
  intro h
  let B := LinearMap.ker (w.component b)
  have m : finrank ℂ B = 3 := hyperplane n
  obtain ⟨Z,l,k,c⟩ := w.common p g m
  obtain ⟨Y,j,e⟩ := w.shared p g m h
  have cross (x : V) (u : x ∈ Z) (y : V) (v : y ∈ Y) :
      w.values (x+y) = w.values x + w.values y := by
    funext i
    rw [Pi.add_apply]
    by_cases f : w.lit B i
    · obtain ⟨r,s⟩ := w.shift (e i f v) x
      rw [r,s,add_zero]
    rw [lit] at f
    push Not at f
    rcases w.vanishing f with r | r
    · obtain ⟨r,s⟩ := w.shift (c i r u) y
      rw [add_comm x,r,s,zero_add]
    rw [r,r,r,zero_add]
  have u : Y ≤ B := by
    obtain ⟨x,z,q⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show Z ≠ ⊥ by
      intro t;rw [t,finrank_bot] at k;contradiction)
    exact fun y v => w.mixed_zero (cross x z y v) (l z) q
  obtain ⟨x,r,s,q⟩ := intersection l u (by rw [m];omega)
  apply n
  apply w.mixed_zero (x := x) _ (l r) q
  funext i
  rw [Pi.add_apply]
  by_cases f : w.lit B i
  · obtain ⟨e',k'⟩ := w.shift (e i f s) a
    rw [add_comm x,e',k',zero_add]
  rw [lit] at f
  push Not at f
  rcases w.vanishing f with o | o
  · obtain ⟨e',k'⟩ := w.shift (c i o r) a
    rw [add_comm x,e',k',zero_add]
  rw [o,o,o,zero_add]

end Vertical.Witness
end Rank41.Ten

#print axioms Rank41.Ten.Vertical.Witness.not_thin
