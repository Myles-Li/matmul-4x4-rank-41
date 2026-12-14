import NineFive

/-! # The domain of the partially defined comparison -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


open Motion
namespace Comparison
variable {A B : T →ₗ[ℂ] Words 40} {τ : T →ₗ[ℂ] V}

def overlaps (A B : T →ₗ[ℂ] Words 40) := (LinearMap.range A).comap B

theorem match_iff {a : T} : a ∈ overlaps A B ↔ ∃ x, A x = B a := Iff.rfl

theorem many {R : Submodule ℂ (Words 40)} (a : LinearMap.range A ≤ R)
    (b : LinearMap.range B ≤ R) (n : finrank ℂ R ≤ 6) (l : 5 ≤ rk A) :
    5 ≤ finrank ℂ (overlaps A B) := by
  have f : (overlaps A B).map B = LinearMap.range A ⊓ LinearMap.range B := by
    apply le_antisymm
    · rintro _ ⟨x,p,rfl⟩
      exact ⟨p,x,rfl⟩
    rintro _ ⟨p,x,rfl⟩
    exact ⟨x,p,rfl⟩
  have j : LinearMap.ker B ≤ overlaps A B := by
    intro x h
    exact match_iff.mpr ⟨0,(map_zero A).trans (LinearMap.mem_ker.mp h).symm⟩
  have t := balance (overlaps A B) B
  rw [f,inf_eq_right.mpr j] at t
  have s := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A) (LinearMap.range B)
  have p := (Submodule.finrank_mono (sup_le a b)).trans n
  have k := B.finrank_range_add_finrank_ker
  rw [dimT] at k
  unfold rk at l
  omega

def sectionOf (A B : T →ₗ[ℂ] Words 40) (τ : T →ₗ[ℂ] V) (i : Fin 4) :=
  overlaps A B ⊓ LinearMap.ker ((LinearMap.proj i).comp τ)

theorem wide (n : 5 ≤ finrank ℂ (overlaps A B)) (τ : T →ₗ[ℂ] V) (i : Fin 4) :
    4 ≤ finrank ℂ (sectionOf A B τ i) := by
  let f := (LinearMap.proj i).comp τ
  have k := balance (overlaps A B) f
  have h := ((overlaps A B).map f).finrank_le
  rw [finrank_self] at h
  exact (show ∀ a b c : ℕ, a+b=c → a≤1 → 5≤c → 4≤b by intros;omega) _ _ _ k h n

theorem spread (l : 5 ≤ rk A) (n : 5 ≤ finrank ℂ (overlaps A B))
    (τ : T →ₗ[ℂ] V) (i : Fin 4) :
    3 ≤ finrank ℂ ((sectionOf A B τ i).map A) := by
  have h := wide n τ i
  have a := balance (sectionOf A B τ i) A
  have j := A.finrank_range_add_finrank_ker
  rw [dimT] at j
  have q := Submodule.finrank_mono (show sectionOf A B τ i ⊓ LinearMap.ker A ≤
    LinearMap.ker A from inf_le_right)
  unfold rk at l
  omega

end Comparison

end Rank41.Nine

#print axioms Rank41.Nine.Comparison.many
#print axioms Rank41.Nine.Comparison.spread
