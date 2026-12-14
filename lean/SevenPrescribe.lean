import SevenLift

/-! # A solution can be prescribed at one eigenvector -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

variable {L : Submodule ℂ Mat4}

theorem eval_surj (full : FullColumn L) : Function.Surjective (m.evaluation L) := by
  intro d
  obtain ⟨f,h,-⟩ := m.extend_solution full d ⊥
    (fun i x hx => by rw [Submodule.mem_bot] at hx; rw [hx,map_zero];exact Submodule.zero_mem _)
    0 (by simp)
  exact ⟨f,h⟩

theorem eval_at (full : FullColumn L) {x : X} {z : V} (e : m.action.Eigen z x)
    (n : x ≠ 0) {M : L} (h : M.val *ᵥ z = 0) :
    ∃ f ∈ LinearMap.ker (m.evaluation L), f x = M := by
  obtain ⟨l,nl,-⟩ := Submodule.exists_le_ker_of_notMem
    (show x ∉ (⊥ : Submodule ℂ X) from n)
  let w := l.smulRight ((l x)⁻¹ • M)
  have wx : w x = M := smul_inv_smul₀ nl M
  have p : m.action.Invariant (Submodule.span ℂ {x}) := by
    intro i v hv
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul,e i]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  obtain ⟨f,k,j⟩ := m.extend_solution full 0 _ p w (by
    intro v hv
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul,local_eval _ _ e,wx,h,smul_zero];rfl)
  exact ⟨f,k,(j _ (Submodule.mem_span_singleton_self _)).trans wx⟩

end Model

end Rank41.Seven

#print axioms Rank41.Seven.Model.eval_at
