import SevenDual

/-! # Detecting the common eigenline inside a prescribed image -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

variable {v : V} {D : End ℂ X}

theorem carries_eigen (d : m.Central D) (l : X →ₗ[ℂ] ℂ)
    (h : ∀ i x, l (D (m.action.op i x)) = v i * l (D x))
    {a : X} (n : l (D a) ≠ 0) :
    ∃ u, m.action.Eigen v (D u) ∧ D u ≠ 0 := by
  obtain ⟨p,⟨b,c⟩,t⟩ := m.dual_lift d l
  refine ⟨p a,?_,?_⟩
  · intro i
    have k (x) : m.trace (D (p (m.action.op i x))) = v i * m.trace (D (p x)) := by
      rw [← c,← c,t,t,h]
    let B := D.comp p
    have j : m.Central B := by
      intro r x
      rw [LinearMap.comp_apply,LinearMap.comp_apply,b,d]
    change m.action.op i (B a) = v i • B a
    apply sub_eq_zero.mp
    apply m.trace_separates
    intro x y z
    have w : m.trace (B (m.action.op i (m.T x (m.T y (m.T z a))))) =
        v i * m.trace (B (m.T x (m.T y (m.T z a)))) := k _
    rw [j] at w
    simp only [m.crosses j] at w
    simp only [map_sub,map_smul,smul_eq_mul]
    change m.trace (m.T x (m.T y (m.T z (m.T (axis i) (B a))))) - _ = 0
    rw [m.comm z (axis i),m.comm y (axis i),m.comm x (axis i)]
    exact sub_eq_zero.mpr w
  · intro e
    apply n
    rw [← t,c,e,map_zero]

end Model

end Rank41.Seven

#print axioms Rank41.Seven.Model.carries_eigen
