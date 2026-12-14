import HorizontalGain

/-! # Nine dimensions forced by a pencil of words on a general section -/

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

theorem small (k : Chosen d v b) (n : v ≠ 0) (l : W ≤ columnsIn (perp v))
    (u : Row r v b W x) (o : Row r v b W y) (z : ∀ i, x i = 0 → y i = 0)
    (h : Tests r v x) (q : ∀ c : ℂ, Tests r v (y - c • x)) :
    finrank ℂ (directions r.F (mask r x) v) ≤ 1 := by
  obtain ⟨s,a,e,f⟩ := essential_subset (F := r.F) n (mask r x)
  have j := plus_one k n h q (u.control l a (fun _ m => m)) (o.control l a z)
  rw [← f] at j ⊢
  by_contra! w
  exact (by decide : ¬7 ≤ 6) (j.trans (limit e r.correct (k.peak _) w))

theorem nine (k : Chosen d v b) (n : v ≠ 0) (l : W ≤ columnsIn (perp v)) (p : Peak W b)
    (u : Row r v b W x) (o : Row r v b W y) (z : ∀ i, x i = 0 → y i = 0)
    (h : Tests r v x) (q : ∀ c : ℂ, Tests r v (y - c • x)) : 9 ≤ finrank ℂ W :=
  (show ∀ a b c : ℕ, 7 ≤ a+b → b≤1 → 3*a ≤ 2*c → 9 ≤ c by intros;omega) _ _ _
    (plus_one k n h q u.included o.included) (small k n l u o z h q) (p.section (perp_dim n) l)

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.small
#print axioms Rank41.Ten.Horizontal.nine
