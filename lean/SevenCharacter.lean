import SevenAtMostOne

/-! # A one-dimensional quotient and a matching eigenvector -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv


variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]

namespace Action
variable (a : Action A) {S : Submodule ℂ A}

/-- A scalar quotient of an invariant space supplies an eigenvector of the same weight. -/
theorem from_character (v : V) (l : A →ₗ[ℂ] ℂ) (S : Submodule ℂ A)
    (s : a.Invariant S) (k : ∃ x ∈ S, l x ≠ 0)
    (p : ∀ i, ∀ x ∈ S, l (a.op i x) = v i * l x) :
    ∃ x ∈ S, x ≠ 0 ∧ a.Eigen v x := by
  have n : S ≠ ⊥ := by
    obtain ⟨x,h,m⟩ := k
    intro e
    rw [e,Submodule.mem_bot] at h
    exact m (h ▸ map_zero _)
  obtain ⟨w,x,u,z,e⟩ := a.eigen s n
  by_cases y : w = v
  · exact ⟨x,u,z,y ▸ e⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp y
  let D := a.op i - w i • LinearMap.id
  have d (x) : D x = a.op i x - w i • x := rfl
  have f (x) (m : x ∈ S) : D x ∈ S := by
    rw [d]
    exact S.sub_mem (s i x m) (S.smul_mem _ m)
  have q : a.Invariant (S.map D) := by
    rintro j _ ⟨b,h,rfl⟩
    exact ⟨_,s j _ h,by rw [d,d,map_sub,map_smul,a.comm]⟩
  have m : ∃ x ∈ S.map D, l x ≠ 0 := by
    obtain ⟨b,h,g⟩ := k
    refine ⟨_,⟨_,h,rfl⟩,?_⟩
    rw [d,map_sub,p _ _ h,map_smul,smul_eq_mul,← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hi)) g
  have lt : finrank ℂ (S.map D) < finrank ℂ S := by
    have t : S ⊓ LinearMap.ker D ≠ ⊥ := by
      have b : x ∈ S ⊓ LinearMap.ker D :=
        ⟨u,LinearMap.mem_ker.mpr (by rw [d,e i,sub_self])⟩
      exact fun v => z (show x ∈ (⊥ : Submodule ℂ A) by rw [← v]; exact b)
    exact (Nat.lt_add_of_pos_right (positive_sub t)).trans_eq (balance S D)
  obtain ⟨r,⟨b,h,rfl⟩,g,j⟩ := from_character v l (S.map D) q m (by
    rintro j _ ⟨b,h,rfl⟩
    exact p _ _ (f b h))
  exact ⟨_,f b h,g,j⟩
termination_by finrank ℂ S
decreasing_by exact lt

end Action

end Rank41.Seven

#print axioms Rank41.Seven.Action.from_character
