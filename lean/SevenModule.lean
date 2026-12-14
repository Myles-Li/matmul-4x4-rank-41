import SevenLinear

/-! # Cyclicity of the contraction operators -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

theorem reduce_onto {S : Submodule ℂ X} (l : m.z ∈ S) (w : ∀ b, ∀ x ∈ S, m.T b x ∈ S) :
    S.map m.reduce = ⊤ := by
  let U := S.map m.reduce
  have zero : ann U = ⊥ := by
    apply bot_unique
    intro a e
    have h (x) (k : x ∈ S) : a ⬝ᵥ m.p x y = 0 := ann_iff.mp e _ ⟨x,k,rfl⟩
    have p : a ∈ LinearMap.ker m.principal := by
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro b
      apply dot_tests
      intro c
      rw [principal_at,m.flip a b,m.sym]
      simpa only [m.at_y] using h _ (w c _ (w b _ l))
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp (m.principal_ker.le p)
    by_cases v : d = 0
    · rw [v,zero_smul]
      exact Submodule.zero_mem _
    exfalso
    apply m.nz
    apply m.trace_separates
    intro a b c
    have t := h _ (w a _ (w b _ (w c _ l)))
    rw [smul_dotProduct,smul_eq_mul] at t
    exact (mul_eq_zero.mp t).resolve_left v
  have a := ann_dim U
  rw [zero,finrank_bot,add_zero] at a
  exact Submodule.eq_top_of_finrank_eq (a.trans dimV.symm)

theorem generates {S : Submodule ℂ X} (l : m.z ∈ S) (w : ∀ b, ∀ x ∈ S, m.T b x ∈ S) :
    S = ⊤ := by
  have i : LinearMap.ker m.reduce ≤ S := by
    rw [← m.self_annihilator]
    rintro _ ⟨a,rfl⟩
    exact w _ _ l
  have d := balance S m.reduce
  rw [m.reduce_onto l w,finrank_top,dimV,inf_eq_right.mpr i,← m.self_annihilator,
    LinearMap.finrank_range_of_inj m.linear_injective,dimV] at d
  exact Submodule.eq_top_of_finrank_eq (d.symm.trans dimX.symm)

end Model

end Rank41.Seven

#print axioms Rank41.Seven.Model.generates
