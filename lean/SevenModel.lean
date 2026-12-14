import SevenNet

/-! # A coordinate model for the eight-dimensional space -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

abbrev X := Fin 8 → ℂ

theorem dimX : finrank ℂ X = 8 := by simp [X]

structure Model (C : Submodule ℂ (End ℂ V)) (y : V) where
  net : Net C y
  p : X →ₗ[ℂ] End ℂ V
  T : V →ₗ[ℂ] End ℂ X
  z : X
  nz : z ≠ 0
  sur : LinearMap.range p = C
  unit : ∀ x, T y x = x
  comm : ∀ a b x, T a (T b x) = T b (T a x)
  flip : ∀ a b x, p (T a x) b = p (T b x) a
  sep : ∀ x, (∀ a, p (T a x) = 0) → x = 0
  zero : p z = 0

namespace Model
variable (m : Model C y)

theorem sym (x : X) (a b : V) : a ⬝ᵥ m.p x b = b ⬝ᵥ m.p x a :=
  m.net.sym _ (m.sur.le ⟨x,rfl⟩) a b

theorem at_y (a : V) (x : X) : m.p (m.T a x) y = m.p x a := by
  rw [m.flip,m.unit]

def trace : X →ₗ[ℂ] ℂ := (dotLeft y).comp ((LinearMap.applyₗ y).comp m.p)

theorem trace_at (x : X) : m.trace x = y ⬝ᵥ m.p x y := rfl

theorem trace_one (a : V) (x : X) : m.trace (m.T a x) = a ⬝ᵥ m.p x y := by
  rw [trace_at,m.at_y,m.sym]

theorem trace_two (a b : V) (x : X) : m.trace (m.T a (m.T b x)) = a ⬝ᵥ m.p x b := by
  rw [trace_one,m.at_y]

theorem trace_separates {x : X}
    (h : ∀ a b c, m.trace (m.T a (m.T b (m.T c x))) = 0) : x = 0 := by
  apply m.sep
  intro c
  apply LinearMap.ext
  intro b
  apply dot_tests
  intro a
  rw [← m.trace_two]
  exact h a b c

end Model

end Rank41.Seven

#print axioms Rank41.Seven.Model.trace_separates
