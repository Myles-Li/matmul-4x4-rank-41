import HorizontalCarrier

/-! # Excluding a full four-dimensional kernel -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


open Rank41.Cub
variable {v : V} {s : Finset (Fin 40)} {F : Square ℂ (Fin 40)}

theorem four (e : Essential F s v) (h : Correct F)
    (p : Peak (isolated F (perp v) s) b) (k : finrank ℂ (directions F s v) = 4)
    (a : 2 ≤ finrank ℂ (sectionAt (isolated F (perp v) s) (perp b)))
    (j : finrank ℂ (Section (perp v) b) = 2)
    (l : Section (perp v) b ≤ carrier (isolated F (perp v) s)) : False := by
  have n := perp_dim e.nz
  have d := full_carrier p n (iso_le _ _ _) a j l
  have m : finrank ℂ (isolated F (perp v) s) ≤ 4 := Nat.le_of_not_gt (no_four e h k)
  have u : sᶜ.card ≤ 16 := by
    obtain ⟨_,t,_⟩ := e.bound h (by decide) (by rw [k];decide)
    have q := isolated_dim F (perp v) s
    rw [n] at q
    have b := s.card_compl_add_card
    rw [Fintype.card_fin] at b
    omega
  have z : isolated F (perp v) s ≤ freeInputs F (sᶜ)ᶜ := by
    rw [compl_compl]
    exact fun M q => ((isolated_iff _ _ _ _).mp q).2
  have c : CorrectOn (retain F sᶜ) (isolated F (perp v) s) := fun _ j _ =>
    retain_eval _ h _ _ _ fun i o => Or.inr (z j i (Finset.mem_compl.mpr o))
  obtain ⟨w,J,g,f⟩ := two_rows p n (iso_le _ _ _) m a (short h n c z u)
  exact flip_short h u z w d g f

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.four
