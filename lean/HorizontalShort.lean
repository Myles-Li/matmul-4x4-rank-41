import HorizontalForce

/-! # Sixteen labels cannot carry a nonzero fiber on every column of a three-space -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


open Rank41.Cub
variable {F : Square ℂ (Fin 40)} {s : Finset (Fin 40)}

theorem many_directions (h : Correct F) {j : V} (n : j ≠ 0)
    (m : finrank ℂ D = 3) (u : ∀ x ∈ D, ∀ i ∉ s, F.right i (vecMulVec x j) = 0) :
    5 ≤ rk (visible (turn F) (perp j) s) := by
  have l : D ≤ directions (turn F) s j := fun x a i e => by rw [Column.turn_left];exact u _ a i e
  obtain ⟨t,p,g,q⟩ := essential_subset (F := turn F) n s
  have v := m.ge.trans (Submodule.finrank_mono l)
  rw [← q] at v
  have z := essential_small (turn_correct h) (by decide) g (by omega)
  have w := isolated_dim (turn F) (perp j) t
  rw [perp_dim n] at w
  apply le_trans _ (smaller_mask p _ _)
  omega

theorem short (h : Correct F) (m : finrank ℂ D = 3)
    (c : CorrectOn (retain F s) W) (z : W ≤ freeInputs F sᶜ) (u : s.card ≤ 16)
    (f : AllColumns W D) : False := by
  let G := retain F s
  obtain ⟨x,a,n,p⟩ := regular G D W (by omega)
  obtain ⟨y,g⟩ := p (f x a)
  have b := g.budget c
  rw [Fintype.card_coe,m] at b
  have i : Inherited F G := ⟨⟨fun i => i.val,fun _ _ p => Subtype.ext p⟩,fun _ => rfl⟩
  obtain ⟨s',k,r⟩ := inherited_rank i
  rw [Fintype.card_coe] at k
  have v : finrank ℂ (pool G) ≤ 1 := by
    by_contra! j
    have d := ann_dim (pool G)
    have e := (projection_bound (turn_correct h) (by decide) (D := ann (pool G)) (by omega) s').1
    omega
  have py := fiber_pool c n g.row
  have t := projected_block c f v
  have o : y ≠ 0 := g.ny
  have q := many_directions h (s := s) o m (fun a j i k => z (t a j y py) _ (Finset.mem_compl.mpr k))
  have w := Column.price_rank (F := F) (s := s) o (LinearMap.range (out G))
    (by rintro _ ⟨x,rfl⟩;exact py x) (by
      intro i a
      exact ⟨Pi.single (⟨i,a⟩ : ↥s) 1,by simp [out,Pi.single_apply,G,retain]⟩)
  change _ + 4 ≤ rk (out G) at w
  omega

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.many_directions
#print axioms Rank41.Ten.Horizontal.short
