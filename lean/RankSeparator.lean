import BinaryMap

/-! # A finite-dimensional substitute for differentiating an algebraic locus -/

noncomputable section
namespace Rank41.Motion
open Module Matrix Rank41.Incidence

open Filter


variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y]

omit [FiniteDimensional ℂ X] in
theorem rank_minor (F : X →ₗ[ℂ] V →ₗ[ℂ] Y) (x : X) (hi : 2 ≤ rk (F x)) :
    ∃ q : X →ₗ[ℂ] X →ₗ[ℂ] ℂ, q x x ≠ 0 ∧ ∀ y, rk (F y) ≤ 1 → q y y = 0 := by
  have h : LinearMap.range (F x) ≠ ⊥ := by
    intro e
    rw [rk,e,finrank_bot] at hi
    contradiction
  obtain ⟨_,⟨a,rfl⟩,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let S := Submodule.span ℂ {F x a}
  have k : ∃ b, F x b ∉ S := by
    by_contra! no
    have l : LinearMap.range (F x) ≤ S := by
      rintro _ ⟨b,rfl⟩; exact no b
    exact Nat.not_le_of_lt hi ((Submodule.finrank_mono l).trans (finrank_span_singleton na).le)
  obtain ⟨b,nb⟩ := k
  obtain ⟨v,nv,hv⟩ := Submodule.exists_le_ker_of_notMem nb
  obtain ⟨u,nu,_⟩ := Submodule.exists_le_ker_of_notMem (show F x a ∉ (⊥ : Submodule ℂ Y)
    by rwa [Submodule.mem_bot])
  let e := fun w : V => (LinearMap.applyₗ w).comp F
  let q := (u.comp (e a)).smulRight (v.comp (e b)) -
    (v.comp (e a)).smulRight (u.comp (e b))
  have eq (y) : q y y = u (F y a) * v (F y b) - v (F y a) * u (F y b) := rfl
  refine ⟨q,?_,?_⟩
  · rw [eq,show v (F x a) = 0 from hv (Submodule.mem_span_singleton_self _),
      zero_mul,sub_zero]
    exact mul_ne_zero nu nv
  intro y hy
  rw [eq]
  by_cases z : F y a = 0
  · rw [z,map_zero,map_zero,zero_mul,zero_mul,sub_self]
  have l : Submodule.span ℂ {F y a} = LinearMap.range (F y) :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨a,rfl⟩) (by rw [finrank_span_singleton z]; exact hy)
  obtain ⟨t,tb⟩ := Submodule.mem_span_singleton.mp
    (show F y b ∈ Submodule.span ℂ {F y a} by rw [l]; exact ⟨b,rfl⟩)
  rw [← tb,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem finite_separation {ι : Type} (x : ι → X) (h : ∀ i,
    ∃ q : X →ₗ[ℂ] X →ₗ[ℂ] ℂ, q (x i) (x i) ≠ 0 ∧ ∀ j, j ≠ i → q (x j) (x j) = 0) : Finite ι := by
  classical
  choose q d z using h
  suffices LinearIndependent ℂ q from this.finite
  rw [linearIndependent_iff']
  intro s g e i hi
  let D : (X →ₗ[ℂ] X →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    (LinearMap.applyₗ (x i)).comp (LinearMap.applyₗ (x i))
  have a := congrArg D e
  rw [map_sum,Finset.sum_eq_single_of_mem i hi,map_smul,map_zero,smul_eq_mul] at a
  · exact (mul_eq_zero.mp a).resolve_right (d i)
  intro j _ n
  rw [map_smul,show D (q j) = 0 from z j i (Ne.symm n),smul_zero]

end Rank41.Motion

#print axioms Rank41.Motion.rank_minor
#print axioms Rank41.Motion.finite_separation
