import TwoNarrow

/-! # Three multipliers prohibit any nontrivial first variation -/

noncomputable section
namespace Rank41.Motion
open Module Matrix Rank41.Incidence

open Filter


variable {Y X : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    {f : T →ₗ[ℂ] Y} {R : T →ₗ[ℂ] V} {D Z : Submodule ℂ Y}
    {A : X →ₗ[ℂ] T →ₗ[ℂ] Y} {U : Submodule ℂ X}

def narrow (U : Submodule ℂ X) (A : X →ₗ[ℂ] T →ₗ[ℂ] Y) (Z : Submodule ℂ Y) :
    Submodule ℂ X where
  carrier := {u | u ∈ U ∧ LinearMap.range (A u) ≤ Z}
  zero_mem' := ⟨U.zero_mem,by rw [map_zero,LinearMap.range_zero]; exact bot_le⟩
  add_mem' := by
    rintro u v ⟨a,b⟩ ⟨c,d⟩
    refine ⟨U.add_mem a c,?_⟩
    rw [map_add]
    rintro _ ⟨p,rfl⟩
    exact Z.add_mem (b ⟨p,rfl⟩) (d ⟨p,rfl⟩)
  smul_mem' := by
    rintro t u ⟨a,b⟩
    refine ⟨U.smul_mem t a,?_⟩
    rw [map_smul]
    rintro _ ⟨p,rfl⟩
    exact Z.smul_mem _ (b ⟨p,rfl⟩)

structure Variation (U : Submodule ℂ X) (A : X →ₗ[ℂ] T →ₗ[ℂ] Y) (B : X)
    (D Z : Submodule ℂ Y) (R : T →ₗ[ℂ] V) : Prop where
  dimD : finrank ℂ D = 8
  dimZ : finrank ℂ Z = 4
  inside : Z ≤ D
  member : B ∈ U
  inj : Function.Injective (A B)
  large : 2 ≤ rk R
  line : ∀ u, A B u ∈ Z ↔ R u = 0
  rad : ∀ W ∈ U, W ≠ 0 → LinearMap.range (A W) ≤ Z → ∀ p : T, p.1 = 0 → R p = 0 → p = 0
  image : ∀ W ∈ U, LinearMap.range (A W) ≤ D
  law : ∀ W ∈ U, Vary (A B) (A W) R
  tail : ∀ W ∈ U, W ≠ 0 → RadialInj (A W)
  fail : ∀ W ∈ U, ¬ Function.Injective (A W) → LinearMap.range (A W) ≤ Z

variable {B : X}

omit [FiniteDimensional ℂ X] in
theorem Variation.one (p : Variation U A B D Z R) :
    finrank ℂ (narrow U A Z) ≤ 1 := by
  by_cases h : narrow U A Z = ⊥
  · rw [h,finrank_bot]; decide
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have sub : narrow U A Z ≤ Submodule.span ℂ {u} := by
    intro v hv
    by_contra bad
    apply two_narrow p.dimD p.dimZ p.inside p.inj (p.image B p.member) p.line (p.rad u hu.1 nu hu.2)
      (g := A u) (k := A v) hu.2 hv.2 (p.law u hu.1) (p.tail u hu.1 nu)
    intro c
    rw [← map_smul,← map_sub]
    have z : v - c • u ∈ U := U.sub_mem hv.1 (U.smul_mem _ hu.1)
    exact ⟨p.law _ z,p.tail _ z (fun e => bad (Submodule.mem_span_singleton.mpr
      ⟨c,(sub_eq_zero.mp e).symm⟩))⟩
  exact (Submodule.finrank_mono sub).trans (finrank_span_singleton nu).le

theorem Variation.two (p : Variation U A B D Z R) : finrank ℂ U ≤ 2 := by
  let H := Submodule.span ℂ {B}
  let J := narrow U A Z
  have a : finrank ℂ H ≤ 1 := by
    simpa [H] using finrank_span_le_card (R := ℂ) ({B} : Set X)
  have sub : U ≤ H ⊔ J := by
    intro W w
    by_contra bad
    have f : Function.Injective (A W) := by
      by_contra j
      exact bad (Submodule.mem_sup_right (show W ∈ J from ⟨w,p.fail W w j⟩))
    apply wide_variation (p.law W w) p.large
      ((Submodule.finrank_mono (sup_le (p.image B p.member) (p.image W w))).trans p.dimD.le)
      p.inj f
    intro c
    rw [← map_smul,← map_sub]
    by_contra j
    have nc : c ≠ 0 := by
      intro z
      rw [z,zero_smul,sub_zero] at j
      exact j p.inj
    have v := U.sub_mem p.member (U.smul_mem c w)
    have m : B - c • W ∈ J := ⟨v,p.fail _ v j⟩
    have y : B ∈ H := Submodule.mem_span_singleton_self _
    have x := (H ⊔ J : Submodule ℂ X).sub_mem (Submodule.mem_sup_left y)
      (Submodule.mem_sup_right m)
    rw [sub_sub_cancel] at x
    exact bad (((H ⊔ J : Submodule ℂ X).smul_mem_iff nc).mp x)
  exact (Submodule.finrank_mono sub).trans ((H.finrank_add_le_finrank_add_finrank J).trans
    (Nat.add_le_add a p.one))

end Rank41.Motion

#print axioms Rank41.Motion.Variation.two
