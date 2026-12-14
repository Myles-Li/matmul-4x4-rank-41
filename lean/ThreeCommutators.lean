import Mathlib

/-!
# A three-direction version of the alternating rank bound
Two pairs of directions can be chosen to share a direction, with the
third commutator zero. Accounting for that relation strengthens the bound.
-/

namespace Rank41
open Module

variable {K : Type*} [Field K]
variable {Q D U : Type*} [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
  [AddCommGroup D] [Module K D] [FiniteDimensional K D]
  [AddCommGroup U] [Module K U]

theorem three_commutators
    (a b c : Q →ₗ[K] D) (r s t : U →ₗ[K] Q)
    (zero : ∀ x, b (t x) = c (s x))
    (onto : ∀ y z, ∃ x, a (s x) - b (r x) = y ∧ a (t x) - c (r x) = z) :
    3 * finrank K D ≤ 4 * finrank K Q := by
  let L : Q × Q × Q →ₗ[K] D := (0 : Q →ₗ[K] D).coprod ((-c).coprod b)
  let H : Q × Q × Q →ₗ[K] D × D :=
    ((-b).coprod (a.coprod 0)).prod ((-c).coprod ((0 : Q →ₗ[K] D).coprod a))
  have sub : LinearMap.range b ≤ LinearMap.range L := by
    rintro _ ⟨x,rfl⟩
    exact ⟨(0,0,x), by simp [L]⟩
  have surv : Function.Surjective (H.domRestrict (LinearMap.ker L)) := by
    rintro ⟨y,z⟩
    obtain ⟨x,hy,hz⟩ := onto y z
    have h : (r x,s x,t x) ∈ LinearMap.ker L := by
      simp [L,zero]
    refine ⟨⟨(r x,s x,t x),h⟩,?_⟩
    change H (r x,s x,t x) = (y,z)
    simp [H,← hy,← hz,sub_eq_add_neg,add_comm]

  have k := (H.domRestrict (LinearMap.ker L)).finrank_range_le
  rw [LinearMap.range_eq_top.mpr surv,finrank_top,finrank_prod] at k
  have l := L.finrank_range_add_finrank_ker
  rw [finrank_prod,finrank_prod] at l
  have cover : (⊤ : Submodule K D) ≤ LinearMap.range a ⊔ LinearMap.range b := by
    intro y _
    obtain ⟨x,hy,_⟩ := onto y 0
    rw [← hy,sub_eq_add_neg]
    exact Submodule.add_mem_sup ⟨_,rfl⟩ ⟨-r x,map_neg _ _⟩
  have d := Submodule.finrank_mono cover
  rw [finrank_top] at d
  have ab := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range a) (LinearMap.range b)
  have bp := Submodule.finrank_mono sub
  have ap := a.finrank_range_le
  omega

end Rank41

#print axioms Rank41.three_commutators
