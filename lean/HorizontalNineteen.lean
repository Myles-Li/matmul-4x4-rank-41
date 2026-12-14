import HorizontalCeiling

/-! # At least nineteen inherited terms for a five-space with every column present -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


open Rank41.Cub
variable {F : Square ℂ (Fin 40)} {ι : Type} [Fintype ι] {G : Square ℂ ι}

def AllColumns (W : Submodule ℂ Mat4) (D : Submodule ℂ V) :=
  ∀ x ∈ D, 1 ≤ finrank ℂ (fiber W x)

theorem nineteen (h : Correct F) (j : Inherited F G) (c : CorrectOn G W)
    (m : finrank ℂ D = 3) (l : W ≤ columnsIn D) (f : AllColumns W D)
    (t : 5 ≤ finrank ℂ W) :
    19 ≤ Fintype.card ι ∧ (6 ≤ finrank ℂ W → 21 ≤ Fintype.card ι) := by
  have y := (three_costs c m l).1 t
  have n := (three_costs c m l).2.1
  by_cases a : 21 ≤ Fintype.card ι
  · omega
  obtain ⟨x,u,o,p⟩ := regular G D W (by omega)
  obtain ⟨b,z⟩ := p (f x u)
  have k := z.budget c
  have r := block_bound _ _ _ l (pool_contains _ _ c)
  obtain ⟨s,d,g⟩ := inherited_rank j
  rw [m] at r k
  have two : finrank ℂ (pool G) = 2 ∨ finrank ℂ (pool G) = 3 := by omega
  rcases two with two | two
  · have v := ann_dim (pool G)
    have i := (projection_bound (turn_correct h) (by decide)
      (D := ann (pool G)) (by omega) s).2.1 (by omega)
    have q := fiber_bound G D W c l u o
    rw [m] at q
    have w := z.tests c (by omega)
    omega
  have i := projection_zero (turn_correct h) (by decide) two s (by omega)
  omega

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.nineteen
