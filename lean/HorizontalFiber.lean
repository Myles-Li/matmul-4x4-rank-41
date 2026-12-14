import HorizontalShrink

/-! # Concentration on the individual lines of a three-space -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


theorem Peak.width (p : Peak W b) (m : finrank ℂ D = 3) (l : W ≤ columnsIn D) :
    finrank ℂ W ≤ 3 * price W b := by
  have h := shrink (B := ⊥) (k := price W b) p l bot_le
  have u := (Submodule.finrank_mono (show W ⊓ columnsIn ⊥ ≤ columnsIn ⊥ from inf_le_right))
  rw [columns_dim,finrank_bot] at u
  rw [m,finrank_bot] at h
  omega

theorem Peak.section (p : Peak W b) (m : finrank ℂ D = 3) (l : W ≤ columnsIn D) :
    3 * finrank ℂ (sectionAt W (perp b)) ≤ 2 * finrank ℂ W := by
  have h := Twv.balance W (atRow b)
  rw [cut_step] at h
  exact (show ∀ u v w : ℕ, u+v=w → w≤3*u → 3*v≤2*w by intros;omega) _ _ _ h (p.width m l)

theorem Peak.each (p : Peak W b) (m : finrank ℂ D = 3) (l : W ≤ columnsIn D)
    {x : V} (e : x ∈ D) (n : x ≠ 0) :
    finrank ℂ W ≤ finrank ℂ (fiber W x) + 2 * price W b := by
  let U := sectionAt W (ray x)
  have h := shrink (B := ray x) (k := price W b) p l
    ((Submodule.span_singleton_le_iff_mem _ _).mpr e)
  rw [m,ray,finrank_span_singleton n] at h
  have a := ray_rank U.subtype n (W := W) (fun v => v.property.1) (fun v c => v.property.2 c)
  rw [rk,LinearMap.finrank_range_of_inj U.subtype_injective] at a
  change finrank ℂ W + 1 * price W b ≤ finrank ℂ U + 3 * price W b at h
  omega

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.Peak.section
#print axioms Rank41.Ten.Horizontal.Peak.each
