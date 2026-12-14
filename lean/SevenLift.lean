import SevenEvaluation

/-! # Solving the evaluation equations relative to an invariant subspace -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

variable {L : Submodule ℂ Mat4}

def FullColumn (L : Submodule ℂ Mat4) :=
  ∀ z : V, z ≠ 0 → ∀ v : V, ∃ M : L, M.val *ᵥ z = v

theorem extend_solution (all : FullColumn L) (d : X →ₗ[ℂ] V)
    (S : Submodule ℂ X) (stable : m.action.Invariant S) (f : X →ₗ[ℂ] L)
    (h : ∀ x ∈ S, m.evaluation L f x = d x) :
    ∃ u, m.evaluation L u = d ∧ ∀ x ∈ S, u x = f x := by
  by_cases n : S = ⊤
  · exact ⟨f,LinearMap.ext (fun x => h x (n.symm ▸ Submodule.mem_top)),fun _ _ => rfl⟩
  obtain ⟨z,x,nx,p⟩ := m.action.modulo stable n
  have nz : z ≠ 0 := by
    have t := m.normalized nx p
    intro e
    rw [e,dotProduct_zero] at t
    exact zero_ne_one t
  obtain ⟨M,k⟩ := all z nz (d x - m.evaluation L f x)
  obtain ⟨l,nl,b⟩ := Submodule.exists_le_ker_of_notMem nx
  let w := l.smulRight ((l x)⁻¹ • M)
  have wx : w x = M := smul_inv_smul₀ nl M
  have v (a) (t : a ∈ S) : w a = 0 := by
    change l a • ((l x)⁻¹ • M) = 0
    rw [show l a = 0 from b t,zero_smul]
  let H := S ⊔ Submodule.span ℂ {x}
  have t : S < H := lt_of_le_of_ne le_sup_left
    (fun e => nx ((sup_eq_left.mp e.symm) (Submodule.mem_span_singleton_self _)))
  have r : H ≤ LinearMap.ker (m.evaluation L (f+w)-d) := by
    apply sup_le
    · intro a ha
      rw [LinearMap.mem_ker,LinearMap.sub_apply,map_add,LinearMap.add_apply,h _ ha,
        m.on_subspace w stable v a ha,add_zero,sub_self]
    rw [Submodule.span_singleton_le_iff_mem _ _,LinearMap.mem_ker,LinearMap.sub_apply,
      map_add,LinearMap.add_apply,m.first_order w p v,wx,k,add_sub_cancel,sub_self]
  obtain ⟨u,hu,j⟩ := extend_solution all d H (m.action.grows stable p) (f+w) (by
    intro a ha
    exact sub_eq_zero.mp (show m.evaluation L (f+w) a - d a = 0 from r ha))
  refine ⟨u,hu,fun a ha => ?_⟩
  rw [j a (t.le ha),LinearMap.add_apply,v _ ha,add_zero]
termination_by 8 - finrank ℂ S
decreasing_by
  have drop := Submodule.finrank_lt_finrank_of_lt t
  have := H.finrank_le.trans dimX.le
  exact (show ∀ a b : ℕ, a < b → b ≤ 8 → 8-b < 8-a by intros;omega) _ _ drop this

end Model

end Rank41.Seven

#print axioms Rank41.Seven.Model.extend_solution
