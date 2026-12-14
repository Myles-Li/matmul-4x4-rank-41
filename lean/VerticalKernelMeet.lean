import VerticalKernelPlane

/-! # Distinct two-dimensional factor kernels have zero intersection -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Vertical.Witness
variable {v : Vertical d} (w : v.Witness)


theorem strict {i : Fin 40} (k : finrank ℂ (w.axis i) ≤ 2) :
    finrank ℂ (LinearMap.ker (w.condition i)) < 16 := by
  have e : LinearMap.ker (w.condition i) ≠ ⊤ := by
    intro z
    have h : w.axis i = ⊤ := top_unique fun a _ =>
      (w.axis_test k a).mpr fun b => z.ge Submodule.mem_top
    rw [h,finrank_top,dimV] at k
    contradiction
  have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr e)
  rwa [finrank_top,dimM] at h

theorem compare (p : d.Intact) (b : r.BroadColumns)
    {i j : Fin 40} (k : finrank ℂ (w.axis i) ≤ 2) (l : finrank ℂ (w.axis j) ≤ 2)
    {a : V} (x : a ∈ w.axis i) (y : a ∈ w.axis j) (n : a ≠ 0) :
    w.axis i ≤ w.axis j := by
  let X := LinearMap.ker (w.condition i)
  let Y := LinearMap.ker (w.condition j)
  have g : firstSlot r < X ⊓ Y := by
    refine lt_of_le_not_ge (le_inf (w.holds p _) (w.holds p _)) ?_
    intro e
    apply n
    exact broad_null r b (fun c => first_iff.mp (e
      ⟨(w.axis_test k _).mp x c,(w.axis_test l _).mp y c⟩))
  have h := Submodule.finrank_lt_finrank_of_lt g
  rw [first_dim] at h
  have eq := Submodule.eq_of_le_of_finrank_le (show X ⊓ Y ≤ X from inf_le_left)
    (show finrank ℂ X ≤ finrank ℂ (X ⊓ Y : Submodule ℂ Mat4) from
      (show ∀ m q : ℕ, m < 16 → 14 < q → m ≤ q by intros;omega) _ _ (w.strict k) h)
  have s : X ≤ Y := eq.ge.trans inf_le_right
  exact fun u m => (w.axis_test l _).mpr fun c => s ((w.axis_test k _).mp m c)

end Vertical.Witness
end Rank41.Ten

#print axioms Rank41.Ten.Vertical.Witness.compare
