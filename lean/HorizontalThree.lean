import HorizontalNineteen

/-! # Excluding a three-dimensional opposite space -/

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

theorem complementary (h : Correct F) (n : v ≠ 0)
    (f : AllColumns (isolated F (perp v) s) (perp v))
    (k : finrank ℂ (directions F s v) = 3) :
    let b := rk (visible (reflect F) (ann (directions F s v)) s)
    s.card + 4*(4-b) + 9 ≤ 40 := by
  let K := directions F s v
  have u : perp v ≤ ground F s := fun x e =>
    has_column ((f x e).trans (Submodule.finrank_mono (show fiber (isolated F (perp v) s) x ≤
      fiber (freeInputs F s) x from fun w p => ((isolated_iff _ _ _ _).mp p).2)))
  have q := output_kernel h n u
  have a := ann_dim K
  have b : finrank ℂ (ann K) = 1 := by change finrank ℂ K = 3 at k;omega
  obtain ⟨r,G,c,d,_⟩ := crop (reflect_correct _ h) (ann K) s
  have w := on_line d b (iso_le _ _ _)
  have j := isolated_dim (reflect F) (ann K) s
  have i := isolated_dim (reflect F).transpose K sᶜ
  have p := s.card_compl_add_card
  rw [ann_ann] at c
  rw [b] at j
  rw [Fintype.card_fin] at w p
  dsimp only [K] at c i j w ⊢
  change rk (visible (reflect F) (ann (directions F s v)) s) + finrank ℂ (isolated (reflect F) (ann (directions F s v)) s) = 4 * 1 at j
  omega

theorem no_three (e : Essential F s v) (h : Correct F)
    (k : finrank ℂ (directions F s v) = 3)
    (l : 5 ≤ finrank ℂ (isolated F (perp v) s))
    (f : AllColumns (isolated F (perp v) s) (perp v)) : False := by
  obtain ⟨_,a,_⟩ := e.bound h (by decide) (by rw [k];decide)
  obtain ⟨u,G,y,c,j⟩ := crop h (perp v) s
  have d := perp_dim e.nz
  have t := nineteen h j c d (iso_le _ _ _) f l
  have q := isolated_dim F (perp v) s
  rw [d] at q
  have z := s.card_compl_add_card
  have i := isolated_dim F.transpose (ann (perp v)) sᶜ
  have p := ann_dim (perp v)
  rw [d] at p
  rw [show finrank ℂ (ann (perp v)) = 1 by omega] at i
  change _ + finrank ℂ (other F (perp v) s) = _ at i
  rw [directions_dim F s e.nz] at i
  rw [Fintype.card_fin] at z t
  have r := essential_small h (by decide) e (by rw [k];decide)
  have m := complementary h e.nz f k
  dsimp only at m
  omega

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.no_three
