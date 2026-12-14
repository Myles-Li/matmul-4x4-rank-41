import TwvStableThree

/-! # A bound on the dimension lost by symmetrization -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}

variable {X Z E : Type} [AddCommGroup E] [Module ℂ E] [Module.Finite ℂ E] [AddCommGroup Z] [Module ℂ Z] [Module.Finite ℂ Z]

abbrev PairsOf (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

theorem ordered_space {d k : ℕ} (size : finrank ℂ E = d) (low : Fintype.card (PairsOf d) ≤ k) (R : X → E) (sur : Function.Surjective R)
    (F : X → E →ₗ[ℂ] Z) (H : Submodule ℂ Z)
    (h : ∀ x y, F x (R y) + F y (R x) ∈ H) :
    ∃ B : Submodule ℂ Z, finrank ℂ B ≤ finrank ℂ H + k ∧ ∀ x u, F x u ∈ B := by
  classical
  let L := finBasisOfFinrankEq ℂ E size
  choose a ha using fun i : Fin d => sur (L i)
  let P : PairsOf d → Z := fun p => F (a p.val.1) (R (a p.val.2))
  let D := Submodule.span ℂ (Set.range P)
  let B := H ⊔ D
  have size : finrank ℂ D ≤ k := by
    have e := finrank_span_le_card (R := ℂ) (Set.range P)
    rw [Set.toFinset_card] at e
    exact e.trans ((Fintype.card_range_le P).trans low)
  refine ⟨B,((H.finrank_add_le_finrank_add_finrank D).trans (Nat.add_le_add le_rfl size)),?_⟩
  have less (i j : Fin d) (hij : i < j) : F (a i) (R (a j)) ∈ B :=
    Submodule.mem_sup_right (Submodule.subset_span ⟨⟨(i,j),hij⟩,rfl⟩)
  have swap (x y : X) (k : F y (R x) ∈ B) : F x (R y) ∈ B :=
    (B.add_mem_iff_left k).mp (Submodule.mem_sup_left (h x y))
  have inside (i j : Fin d) : F (a i) (R (a j)) ∈ B := by
    rcases lt_trichotomy i j with p|rfl|p
    · exact less i j p
    · have u : F (a i) (R (a i)) + F (a i) (R (a i)) ∈ B :=
        Submodule.mem_sup_left (h _ _)
      rw [← two_smul ℂ] at u
      exact (B.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)).mp u
    · exact swap _ _ (less j i p)
  have generate (x : X) (k : ∀ i, F x (R (a i)) ∈ B) (u : E) : F x u ∈ B := by
    rw [← L.sum_repr u,map_sum]
    exact B.sum_mem fun i _ => by rw [map_smul,← ha]; exact B.smul_mem _ (k i)
  intro x
  exact generate x fun i => swap x (a i) (generate _ (inside i) _)

end Rank41.Twv

#print axioms Rank41.Twv.ordered_space
