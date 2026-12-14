import NoLightPlane
import SmoothColumns

/-! # Linear maps with a common two-dimensional source and varying kernel -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


open Pencil

theorem line_pencil {X : Type} [AddCommGroup X] [Module ℂ X]
    (L : V →ₗ[ℂ] V →ₗ[ℂ] X) {K : Submodule ℂ V} (d : finrank ℂ K = 2)
    {x y : V} (hy : y ≠ 0) (nx : x ≠ 0) (e : L y x = 0) (max : ∀ w, rk (L w) ≤ rk (L y))
    (sub : ∀ w, w ≠ 0 → LinearMap.ker (L w) ≤ K)
    (var : ∀ w, L w x ∈ LinearMap.range ((L y).domRestrict K))
    (non : ∃ w, L w x ≠ 0) :
    ∃ D : Submodule ℂ X, finrank ℂ D ≤ 1 ∧ ∀ w z, z ∈ K → L w z ∈ D := by
  let A := fun w => (L w).domRestrict K
  have bound (w) : rk (A w) ≤ 1 := by
    by_cases n : w = 0
    · subst w
      have z : A 0 = 0 := by unfold A; rw [map_zero]; rfl
      rw [rk,z,LinearMap.range_zero,finrank_bot]; decide
    have b : 0 < finrank ℂ (LinearMap.ker (L y)) :=
      (Nat.pos_iff_ne_zero.trans Submodule.finrank_eq_zero.not).mpr (fun t => nx (t.le (show x ∈ LinearMap.ker (L y) from e)))
    have r := (L y).finrank_range_add_finrank_ker
    have t := (L w).finrank_range_add_finrank_ker
    have q := max w
    unfold rk at q
    have nb : LinearMap.ker (L w) ≠ ⊥ := (Nat.pos_iff_ne_zero.trans Submodule.finrank_eq_zero.not).mp (by omega)
    obtain ⟨z,m,v⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nb
    have h : 0 < finrank ℂ (LinearMap.ker (A w)) :=
      (Nat.pos_iff_ne_zero.trans Submodule.finrank_eq_zero.not).mpr (fun c => v (congrArg Subtype.val
        (show (⟨z,sub w n m⟩ : K) = 0 from c.le m)))
    have f := (A w).finrank_range_add_finrank_ker
    unfold rk
    omega
  let D := LinearMap.range (A y)
  refine ⟨D,bound y,?_⟩
  have contained (w : V) (n : L w x ≠ 0) (u : V) (hu : u ∈ K) : L w u ∈ D := by
    have l : x ∈ K := sub _ hy e
    have b : Submodule.span ℂ {L w x} ≤ LinearMap.range (A w) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨⟨x,l⟩,rfl⟩
    have c := Submodule.eq_of_le_of_finrank_le b ((bound w).trans (finrank_span_singleton n).ge)
    exact ((Submodule.span_singleton_le_iff_mem _ _).mpr (var w))
      (c.ge (show L w u ∈ LinearMap.range (A w) from ⟨⟨u,hu⟩,rfl⟩))
  obtain ⟨w,n⟩ := non
  intro v z hz
  by_cases k : L v x = 0
  · have t := contained (v+w) (by rw [map_add,LinearMap.add_apply,k,zero_add]; exact n) z hz
    rw [map_add,LinearMap.add_apply] at t
    exact (D.add_mem_iff_left (contained w n z hz)).mp t
  exact contained v k z hz

end Rank41.Restriction

#print axioms Rank41.Restriction.line_pencil
