import HorizontalAdapt

/-! # The exceptional projection forces a full opposite four-space -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


open Rank41.Cub
variable {F : Square ℂ (Fin 40)} {s : Finset (Fin 40)} {v : V}

theorem force (h : Correct F) (e : Essential F s v)
    (l : W ≤ isolated F (perp v) s) (w : finrank ℂ W ≤ 5) (p : Peak W b)
    (j : 6 ≤ finrank ℂ (sectionAt W (perp b)) + finrank ℂ (directions F s v)) :
    finrank ℂ (directions F s v) = 4 := by
  have d := perp_dim e.nz
  have c := l.trans (iso_le _ _ _)
  have q := p.section d c
  have u := (directions F s v).finrank_le.trans dimV.le
  by_contra a
  have t : finrank ℂ (directions F s v) = 3 := by omega
  have y : finrank ℂ W = 5 := by omega
  apply no_three e h t (y.ge.trans (Submodule.finrank_mono l))
  intro x m
  by_cases z : x = 0
  · have f : fiber (isolated F (perp v) s) x = ⊤ := top_unique fun _ _ => (mem_fiber _).mpr
      (by rw [z,zero_vecMulVec];exact Submodule.zero_mem _)
    rw [f,finrank_top,dimV];decide
  apply le_trans _ (Submodule.finrank_mono (show fiber W x ≤ fiber (isolated F (perp v) s) x from
    fun _ k => l k))
  have r := p.each d c m z
  have g : price W b + finrank ℂ (sectionAt W (perp b)) = finrank ℂ W := by
    have b := Twv.balance W (atRow b)
    rw [cut_step] at b
    exact b
  omega

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.force
