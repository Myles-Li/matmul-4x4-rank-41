import QuintPivot

/-! # Detecting the motion of the kernel by one extra coordinate -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

namespace Pivot
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    {A : V →ₗ[ℂ] X →ₗ[ℂ] Y} {y : V} {u : X} {q : Y →ₗ[ℂ] ℂ}


omit [FiniteDimensional ℂ Y] in
theorem outside_kernel (f : X →ₗ[ℂ] Y) (p : 2 ≤ rk f) (l : X →ₗ[ℂ] ℂ) :
    ∃ x, l x = 0 ∧ f x ≠ 0 := by
  by_contra! h
  have k := (p.trans (rk_mono h)).trans (LinearMap.range l).finrank_le
  rw [finrank_self] at k
  contradiction

omit [FiniteDimensional ℂ Y] in
theorem turn {a b : Y} (n : b ≠ 0) (m : b ∈ line a) : a ∈ line b := by
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp m
  have j : c ≠ 0 := fun v => n (by rw [← e,v,zero_smul])
  exact Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [← e,inv_smul_smul₀ j]⟩

variable (h : Data A y u q)
include h

theorem directed {w : V} (m : q.comp (A w) ≠ 0) {x : X} (n : A y x ≠ 0)
    (p : q (A w x) = 0) : A w u ∈ line (A y x) := by
  by_cases l : A w u = 0
  · rw [l];exact Submodule.zero_mem _
  exact turn n (alignment h m l p)

theorem detect {w : V} (n : A w u ≠ 0) : q.comp (A w) ≠ 0 := by
  intro b
  have same (z : V) (e : q.comp (A z) ≠ 0) : A z u ∈ line (A w u) := by
    obtain ⟨x,p,d⟩ := outside_kernel (A y) h.two.ge (q.comp (A z))
    have t : q.comp (A (z+w)) = q.comp (A z) := by rw [map_add,LinearMap.comp_add,b,add_zero]
    have k := directed h e d p
    have a := directed h (show q.comp (A (z+w)) ≠ 0 by rw [t];exact e) d
      (show q.comp (A (z+w)) x = 0 by rw [t];exact p)
    rw [map_add,LinearMap.add_apply] at a
    have j := turn n (((line _).add_mem_iff_right k).mp a)
    exact (show line (A y x) ≤ line (A w u) from
      (Submodule.span_singleton_le_iff_mem _ _).mpr j) k
  have sub : LinearMap.range (A.flip u) ≤ line (A w u) := by
    rintro _ ⟨z,rfl⟩
    by_cases v : q.comp (A z) = 0
    · obtain ⟨t,l⟩ := h.out
      have k := same (t+z) (by rw [map_add,LinearMap.comp_add,v,add_zero];exact l)
      rw [map_add,LinearMap.add_apply] at k
      exact ((line _).add_mem_iff_right (same t l)).mp k
    exact same z v
  rw [h.hit] at sub
  have k := h.two.ge.trans (Submodule.finrank_mono sub)
  rw [line,finrank_span_singleton n] at k
  contradiction

end Pivot

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Pivot.detect
