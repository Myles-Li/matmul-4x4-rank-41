import TenDirections

/-! # Independent pairs of generators -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

structure PairBasis (S : Submodule ℂ X) (a b : X) : Prop where
  first : a ∈ S
  second : b ∈ S
  independent : ∀ c : ℂ, b ≠ c • a
  reverse : ∀ c : ℂ, a ≠ c • b
  covers : ∀ x ∈ S, ∃ c d : ℂ, x = c • a + d • b

theorem two_generators {S : Submodule ℂ X} (d : finrank ℂ S = 2) :
    ∃ a b, PairBasis S a b := by
  obtain ⟨L⟩ := two_equiv (X := S) d
  refine ⟨(L e₀).val,(L e₁).val,⟨(L e₀).property,(L e₁).property,?_,?_,?_⟩⟩
  · intro c h
    have e : e₁ = c • e₀ := L.injective (by rw [map_smul]; exact Subtype.ext h)
    simpa using congrArg Prod.snd e
  · intro c h
    have e : e₀ = c • e₁ := L.injective (by rw [map_smul]; exact Subtype.ext h)
    simpa using congrArg Prod.fst e
  intro v h
  obtain ⟨⟨a,b⟩,k⟩ := L.surjective ⟨v,h⟩
  refine ⟨a,b,congrArg Subtype.val (show (⟨v,h⟩ : S) = a • L e₀ + b • L e₁ from ?_)⟩
  rw [← k,← map_smul,← map_smul,← map_add]
  simp

omit [FiniteDimensional ℂ X] in
theorem PairBasis.contained {S H : Submodule ℂ X} {a b : X} (p : PairBasis S a b)
    (u : a ∈ H) (v : b ∈ H) : S ≤ H := by
  intro x h
  obtain ⟨c,d,rfl⟩ := p.covers x h
  exact H.add_mem (H.smul_mem c u) (H.smul_mem d v)

end Rank41.Ten

#print axioms Rank41.Ten.two_generators
#print axioms Rank41.Ten.PairBasis.contained
