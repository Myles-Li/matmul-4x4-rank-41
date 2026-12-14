import TwvOrdered

/-! # A dimension estimate extended to simultaneous evaluations -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


variable {E Z : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

def Expands (r : Radial 40) (F : Mat4 → E →ₗ[ℂ] Z) :=
  ∀ (A : Submodule ℂ E) (B : Submodule ℂ Z),
    (∀ M ∈ firstSlot r, ∀ x ∈ A, F M x ∈ B) → 8 * finrank ℂ A ≤ finrank ℂ B

theorem expand_arrays {F : Mat4 → E →ₗ[ℂ] Z} (hi : Expands r F)
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (A : Submodule ℂ (W →ₗ[ℂ] E)) (B : Submodule ℂ (W →ₗ[ℂ] Z))
    (h : ∀ M ∈ firstSlot r, ∀ x ∈ A, (F M).comp x ∈ B) :
    8 * finrank ℂ A ≤ finrank ℂ B := by
  by_cases n : A = ⊥
  · rw [n,finrank_bot,mul_zero]; exact Nat.zero_le _
  obtain ⟨l,m,nl⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  obtain ⟨w,nw⟩ : ∃ w, l w ≠ 0 := by
    by_contra! z
    exact nl (LinearMap.ext z)
  let p : (W →ₗ[ℂ] E) →ₗ[ℂ] E := LinearMap.applyₗ w
  let q : (W →ₗ[ℂ] Z) →ₗ[ℂ] Z := LinearMap.applyₗ w
  have d := hi (A.map p) (B.map q) (by
    rintro M t _ ⟨x,hx,rfl⟩
    exact ⟨_,h _ t _ hx,rfl⟩)
  have lt : A ⊓ LinearMap.ker p < A := lt_of_le_of_ne inf_le_left
    (fun e => nw (show l ∈ A ⊓ LinearMap.ker p from e.ge m).2)
  have k := Submodule.finrank_lt_finrank_of_lt lt
  have u := expand_arrays hi (A ⊓ LinearMap.ker p) (B ⊓ LinearMap.ker q) (by
    rintro M t x ⟨hx,v⟩
    exact ⟨h _ t _ hx, show F M (x w) = 0 by rw [show x w = 0 from v,map_zero]⟩)
  rw [← balance A p,← balance B q,Nat.mul_add]
  exact Nat.add_le_add d u
termination_by finrank ℂ A
decreasing_by exact k

end Rank41.Twv

#print axioms Rank41.Twv.expand_arrays
