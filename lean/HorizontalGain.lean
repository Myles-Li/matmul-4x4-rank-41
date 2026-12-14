import HorizontalMask

/-! # An extra dimension for two independent lifts -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


open Rank41.Cub
variable {v : V} {x y : Words 40}

theorem Row.included (h : Row r v b W x) :
    (cuts r (Section (perp v) b)).map (weight r x) ≤
      (sectionAt W (perp b)).map (Slc.record r.F r.i r.j) := by
  rintro _ ⟨M,m,rfl⟩
  obtain ⟨B,a,e⟩ := h M m
  exact ⟨B,a,e.symm⟩

theorem plus_one (k : Chosen d v b) (n : v ≠ 0) (h : Tests r v x)
    (q : ∀ c : ℂ, Tests r v (y - c • x))
    (l : (cuts r (Section (perp v) b)).map (weight r x) ≤ W.map (Slc.record r.F r.i r.j))
    (u : (cuts r (Section (perp v) b)).map (weight r y) ≤ W.map (Slc.record r.F r.i r.j)) :
    7 ≤ finrank ℂ W + finrank ℂ (directions r.F (mask r x) v) := by
  let X := cuts r (Section (perp v) b)
  have a : 6 ≤ finrank ℂ X := cuts_lower k.dim r
  have f : ¬ X ≤ vanishOn (perp v) := by
    intro e
    have m : X ≤ cuts r (perp v) := le_inf e inf_le_right
    exact (by decide : ¬6 ≤ 4) (a.trans ((Submodule.finrank_mono m).trans (cuts_upper n r)))
  have strict := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge l
    (fun e => ratio h q (W := X) inf_le_right f (u.trans e)))
  have j := strict.trans_le (Submodule.finrank_map_le _ _)
  have b := Twv.balance X (weight r x)
  exact (show ∀ a b c d e : ℕ, 6 ≤ a → b+c=a → b<d → c≤e → 7≤d+e by
    intros;omega) _ _ _ _ _ a b j (h.count t.cov n _)

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.plus_one
