import VerticalRestriction

/-! # A common plane for products nonzero on the section -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Vertical.Witness
variable {v : Vertical d} (w : v.Witness)


theorem bound_axis {B : Submodule ℂ V} (h : finrank ℂ B = 3) (i : Fin 40) :
    finrank ℂ (w.axis i) ≤ 1 + finrank ℂ (B ⊓ w.axis i : Submodule ℂ V) := by
  have s := Submodule.finrank_sup_add_finrank_inf_eq B (w.axis i)
  have l := (Submodule.finrank_le (B ⊔ w.axis i : Submodule ℂ V)).trans dimV.le
  rw [h] at s
  omega

theorem shared (p : d.Intact) (b : r.BroadColumns) {B : Submodule ℂ V}
    (m : finrank ℂ B = 3) (h : w.thin B) :
    ∃ Y : Submodule ℂ V, 2 ≤ finrank ℂ Y ∧ ∀ i, w.lit B i → Y ≤ w.axis i := by
  by_cases a : ∃ i, w.lit B i
  · obtain ⟨i,n⟩ := a
    by_cases k : 2 ≤ finrank ℂ (B ⊓ w.axis i : Submodule ℂ V)
    · exact ⟨_,k,fun _ l => (w.restricted_le h n l).trans inf_le_right⟩
    have e (j : Fin 40) (g : w.lit B j) : finrank ℂ (w.axis j) ≤ 2 := by
      have q := Submodule.finrank_mono (w.restricted_le h g n)
      have z := w.bound_axis m j
      exact (show ∀ i j k : ℕ, ¬2 ≤ i → j ≤ i → k ≤ 1+j → k ≤ 2 by
        intros;omega) _ _ _ k q z
    obtain ⟨x,u,l,r⟩ := intersection (show B ≤ ⊤ from le_top) (show w.axis i ≤ ⊤ from le_top)
      (by rw [finrank_top,dimV,m];have := w.axis_dim i;omega)
    exact ⟨_,w.axis_dim i,fun j g => w.compare p b (e i n) (e j g) l
      (w.restricted_le h n g ⟨u,l⟩).2 r⟩
  exact ⟨B,by omega,fun i e => (a ⟨i,e⟩).elim⟩

end Vertical.Witness
end Rank41.Ten

#print axioms Rank41.Ten.Vertical.Witness.shared
