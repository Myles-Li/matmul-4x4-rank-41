import HorizontalFullKernel

/-! # A single nonzero local tensor needs more than five dimensions -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


open Rank41.Cub
variable {v : V} {T : Tensor 40}

theorem Chosen.loss (k : Chosen d v b) (n : v ≠ 0) (l : W ≤ columnsIn (perp v))
    (u : finrank ℂ W ≤ 5) (p : ∀ s, Peak (W ⊓ isolated r.F (perp v) s) b)
    (a : T ∈ Here t v b) (z : T ≠ 0) (j : Realizes r W T) : False := by
  obtain ⟨w,q⟩ := ((t.pool_iff _).mp (here_iff.mp a).1).1.2.2
  obtain ⟨h,o⟩ := k.word a z q
  obtain ⟨s,i,e,f⟩ := essential_subset (F := r.F) n (mask r w)
  let U := W ⊓ isolated r.F (perp v) s
  have y : 6 ≤ finrank ℂ (sectionAt U (perp b)) + finrank ℂ (directions r.F s v) := by
    rw [f]
    have m := (Submodule.finrank_mono ((o W j).both l i)).trans (Submodule.finrank_map_le _ _)
    exact (show ∀ a b c d e : ℕ, 6 ≤ a → b+c=a → b≤d → c≤e → 6≤d+e by
      intros;omega) _ _ _ _ _ (cuts_lower k.dim r)
        (Twv.balance _ (weight r w)) m (h.count t.cov n _)
  have g := force r.correct e inf_le_right ((Submodule.finrank_mono inf_le_left).trans u) (p s) y
  apply four e r.correct (k.peak s) g _ k.dim
  · obtain ⟨m,r',b'⟩ := here_iff.mp a
    obtain ⟨x,c⟩ := d.coefficients.surjective ⟨T,m⟩
    have eq : d.term x = T := congrArg Subtype.val c
    subst T
    exact k.support (fun t => z (by rw [t,map_zero])) b' r' q i
  apply le_trans _ (Submodule.finrank_mono (show sectionAt U (perp b) ≤
    sectionAt (isolated r.F (perp v) s) (perp b) from inf_le_inf_right _ inf_le_right))
  rw [g] at y
  omega

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.Chosen.loss
