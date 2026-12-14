import MinorErase
import MinorDichotomy

/-! # Small simultaneous second evaluation spaces -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter

open Pencil Restriction CoefficientRankSum RectangularCompletion
variable {F : Square ℂ (Fin 40)} {D : Submodule ℂ V} {s : Finset (Fin 40)} {z y : V}


open Poles
def unpack (s : Finset (Fin 40)) : Words 40 →ₗ[ℂ] ↥s → ℂ :=
  LinearMap.pi (fun i => LinearMap.proj i.val)

theorem unpack_at (a b : V) : unpack s (Cub.reads F s a b) =
    whole F s (vecMulVec a b) := funext fun i => test_eq i.property b

theorem restricted (a : V) (ha : a ∈ D) :
    LinearMap.range (Cub.reads F s a) ≤
      (LinearMap.range (visible F D s)).comap (unpack s) := by
  rintro _ ⟨b,rfl⟩
  exact ⟨⟨_,outer_columns ha b⟩,(unpack_at _ _).symm⟩

theorem spread (c : Correct F) (d : finrank ℂ D = 2) {U : Submodule ℂ (Words 40)}
    (lo : finrank ℂ U ≤ 3)
    (all : ∀ a, LinearMap.range (Cub.reads F s a) ≤ U)
    (sub : U ≤ (LinearMap.range (visible F D s)).comap (unpack s)) :
    s.card ≤ 9 := by
  have h : LinearMap.range (whole F s) ≤ U.map (unpack s) := by
    rintro _ ⟨M,rfl⟩
    rw [sum_columns M,map_sum]
    apply Submodule.sum_mem
    intro i _
    exact ⟨_,all _ ⟨_,rfl⟩,unpack_at _ _⟩
  have a := erasure c d (h.trans (Submodule.map_le_iff_le_comap.mpr sub))
  have b : LinearMap.range (visible F D s) ≤ U.map (unpack s) := by
    rintro _ ⟨M,rfl⟩
    exact h ⟨M.val,rfl⟩
  have k := (Submodule.finrank_mono b).trans ((Submodule.finrank_map_le _ _).trans lo)
  have m := isolated_dim F D s
  rw [d] at m
  unfold rk at m
  have t := s.card_compl_add_card
  rw [Fintype.card_fin] at t
  omega

end Rank41.Minor

#print axioms Rank41.Minor.spread
