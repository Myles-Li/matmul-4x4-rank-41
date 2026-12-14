import QuintProportional

/-! # A projection of a linear family of maps of rank at most two -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

namespace Pivot
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    {A : V →ₗ[ℂ] X →ₗ[ℂ] Y} {y : V} {u : X} {q : Y →ₗ[ℂ] ℂ}


def line (v : Y) := Submodule.span ℂ {v}

theorem slice {g : X →ₗ[ℂ] Y} (d : rk g ≤ 2) (n : q.comp g ≠ 0) (e : q (g u) = 0)
    (v : g u ≠ 0) {x : X} (m : q (g x) = 0) : g x ∈ line (g u) := by
  let U := LinearMap.range g ⊓ LinearMap.ker q
  have h : U < LinearMap.range g := by
    apply lt_of_le_not_ge inf_le_left
    exact fun t => n (LinearMap.ext fun z => (t (show g z ∈ LinearMap.range g from ⟨z,rfl⟩)).2)
  have b := (Submodule.finrank_lt_finrank_of_lt h).trans_le d
  have l : line (g u) ≤ U := (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨⟨u,rfl⟩,e⟩
  exact (Submodule.eq_of_le_of_finrank_le l (by
    rw [line,finrank_span_singleton v];exact Nat.le_of_lt_succ b)).ge ⟨⟨x,rfl⟩,m⟩

structure Data (A : V →ₗ[ℂ] X →ₗ[ℂ] Y) (y : V) (u : X) (q : Y →ₗ[ℂ] ℂ) : Prop where
  bound : ∀ w, rk (A w) ≤ 2
  two : rk (A y) = 2
  hit : LinearMap.range (A.flip u) = LinearMap.range (A y)
  center : A y u = 0
  vanish : ∀ x, q (A y x) = 0
  out : ∃ w, q.comp (A w) ≠ 0

variable (h : Data A y u q)
include h

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] in
theorem Data.seen (w : V) : q (A w u) = 0 := by
  have m : A w u ∈ LinearMap.range (A y) := h.hit.le ⟨w,rfl⟩
  obtain ⟨x,e⟩ := m
  rw [← e,h.vanish]

theorem alignment {w : V} (b : q.comp (A w) ≠ 0) (d : A w u ≠ 0)
    {x : X} (p : q (A w x) = 0) : A y x ∈ line (A w u) := by
  have n : q.comp (A (w-y)) ≠ 0 := by
    intro z
    apply b
    apply LinearMap.ext
    intro a
    have m : q (A (w-y) a) = 0 := LinearMap.congr_fun z a
    rwa [map_sub,LinearMap.sub_apply,map_sub,h.vanish,sub_zero] at m
  have e : A (w-y) u = A w u := by rw [map_sub,LinearMap.sub_apply,h.center,sub_zero]
  have t := slice (h.bound (w-y)) n (h.seen _) (e ▸ d : A (w-y) u ≠ 0)
    (x := x) (by rw [map_sub,LinearMap.sub_apply,map_sub,p,h.vanish,sub_zero])
  rw [e,map_sub,LinearMap.sub_apply] at t
  exact ((line _).sub_mem_iff_right (slice (h.bound w) b (h.seen _) d p)).mp t

end Pivot

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Pivot.alignment
