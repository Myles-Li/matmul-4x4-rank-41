import SevenCharacter

/-! # A prescribed eigenvalue on a quotient -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv


variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]

namespace Action
variable (a : Action A) {S : Submodule ℂ A}

theorem above (v : V) (l : A →ₗ[ℂ] ℂ)
    (h : a.Invariant S) (z : S ≤ LinearMap.ker l) {B : Submodule ℂ A}
    (b : a.Invariant B) (k : ∃ x ∈ B, l x ≠ 0)
    (p : ∀ i, ∀ x ∈ B, l (a.op i x) = v i * l x) :
    ∃ x ∈ B, x ∉ S ∧ ∀ i, a.op i x - v i • x ∈ S := by
  obtain ⟨d,e⟩ := Extn.factor_ker S.mkQ l (by
    intro x u
    exact z ((Submodule.Quotient.mk_eq_zero _).mp u))
  have t : (a.quotient h).Invariant (B.map S.mkQ) := by
    rintro i _ ⟨x,m,rfl⟩
    exact ⟨_,b i x m,rfl⟩
  have u : ∃ x ∈ B.map S.mkQ, d x ≠ 0 := by
    obtain ⟨x,m,n⟩ := k
    exact ⟨_,⟨x,m,rfl⟩,by rwa [← e]⟩
  obtain ⟨_,⟨x,m,rfl⟩,n,j⟩ := (a.quotient h).from_character v d _ t u (by
    rintro i _ ⟨x,g,rfl⟩
    change d (S.mkQ (a.op i x)) = v i * d (S.mkQ x)
    rw [← e,← e,p i _ g])
  refine ⟨x,m,fun q => n ((Submodule.Quotient.mk_eq_zero _).mpr q),fun i => ?_⟩
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change S.mkQ (_ - _) = 0
  rw [map_sub,map_smul]
  exact sub_eq_zero.mpr (j i)

end Action

end Rank41.Seven

#print axioms Rank41.Seven.Action.above
