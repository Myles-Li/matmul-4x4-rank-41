import CyclicEvaluation

/-! # Extending a solution from a stable subspace -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}

namespace Motion
variable (m : Motion X y)

variable {L : Submodule ℂ Mat4}

theorem extend_solution (all : Seven.Model.FullColumn L) (d : X →ₗ[ℂ] V)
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
termination_by finrank ℂ X - finrank ℂ S
decreasing_by
  have drop := Submodule.finrank_lt_finrank_of_lt t
  have := H.finrank_le
  exact (show ∀ a b c : ℕ, a < b → b ≤ c → c-b < c-a by intros;omega) _ _ _ drop this

end Motion

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Motion.extend_solution
