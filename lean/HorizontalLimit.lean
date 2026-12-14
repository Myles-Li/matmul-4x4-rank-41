import HorizontalFiber

/-! # A support obstruction on a maximal two-plane section -/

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

theorem no_four (e : Essential F s v) (h : Correct F)
    (k : finrank ℂ (directions F s v) = 4)
    (l : 5 ≤ finrank ℂ (isolated F (perp v) s)) : False := by
  obtain ⟨_,a,_⟩ := e.bound h (by decide) (by rw [k];decide)
  obtain ⟨u,G,y,c,_⟩ := crop h (perp v) s
  have d := perp_dim e.nz
  have t := (three_costs c d (iso_le _ _ _)).1 l
  have q := isolated_dim F (perp v) s
  rw [d] at q
  have z := s.card_compl_add_card
  have j := isolated_dim F.transpose (ann (perp v)) sᶜ
  have p := ann_dim (perp v)
  rw [d] at p
  rw [show finrank ℂ (ann (perp v)) = 1 by omega] at j
  change _ + finrank ℂ (other F (perp v) s) = _ at j
  rw [directions_dim F s e.nz] at j
  rw [Fintype.card_fin] at z t
  have r := essential_small h (by decide) e (by rw [k];decide)
  omega

theorem limit (e : Essential F s v) (h : Correct F)
    (p : Peak (isolated F (perp v) s) b) (k : 2 ≤ finrank ℂ (directions F s v)) :
    finrank ℂ (sectionAt (isolated F (perp v) s) (perp b)) +
      finrank ℂ (directions F s v) ≤ 6 := by
  let W := isolated F (perp v) s
  let u := finrank ℂ (directions F s v)
  have l : u ≤ 4 := (directions F s v).finrank_le.trans dimV.le
  have a : finrank ℂ W + u < 10 := essential_small h (by decide) e k
  have d := perp_dim e.nz
  have r := p.section d (iso_le _ _ _)
  by_contra! bad
  have g : finrank ℂ (directions F s v) = 3 ∨ finrank ℂ (directions F s v) = 4 := by
    dsimp only [u,W] at l a;omega
  rcases g with g|g
  · apply e.not_three h (by decide) _ g
    intro x m
    by_cases z : x = 0
    · have f : fiber (freeInputs F s) x = ⊤ := top_unique (fun a _ => (mem_fiber _).mpr
        (by rw [z,zero_vecMulVec];exact Submodule.zero_mem _))
      rw [f,finrank_top,dimV];decide
    have w : W ≤ freeInputs F s := fun B f => ((isolated_iff _ _ _ _).mp f).2
    have j : fiber W x ≤ fiber (freeInputs F s) x := fun _ m => w m
    apply le_trans _ (Submodule.finrank_mono j)
    have c := p.each d (iso_le _ _ _) m z
    have t := Twv.balance W (atRow b)
    rw [cut_step] at t
    unfold price at c
    dsimp only [W,u] at a t ⊢
    unfold sectionAt at bad r
    omega
  apply no_four e h g
  omega

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.limit
