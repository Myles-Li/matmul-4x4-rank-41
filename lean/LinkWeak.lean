import LinkKernel

/-! # The weak equations on rows of an input matrix -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t} (m : Model d)


namespace Model

theorem pairing (x : X) (M : firstSlot r) (l : DualX) (u : V) :
    u ⬝ᵥ m.evaluation (simple x M) l = l (m.B (vecMul u M.val) x) := by
  rw [m.eval_simple,LinearMap.sum_apply,dotProduct_sum]
  conv_rhs => rw [← coord_sum (vecMul u M.val),map_sum,LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [simple_apply,dotProduct_smul,dotProduct_mulVec,map_smul,LinearMap.smul_apply,
    map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  simp [Seven.axis]

def testLine : DualX →ₗ[ℂ] Dual ℂ V := (m.B.flip m.z).dualMap

def weak : Submodule ℂ (Source r) :=
  (LinearMap.range (m.testLine.lcomp ℂ V)).comap m.evaluation

theorem weak_dim : finrank ℂ (m.weak.map m.evaluation) ≤ 16 := by
  have p : m.weak.map m.evaluation ≤ LinearMap.range (m.testLine.lcomp ℂ V) := by
    rintro _ ⟨f,h,rfl⟩
    exact h
  exact (Submodule.finrank_mono p).trans ((m.testLine.lcomp ℂ V).finrank_range_le.trans
    (by rw [finrank_linearMap,Subspace.dual_finrank_eq,dimV]))

theorem weak_simple (x : X) (M : firstSlot r)
    (h : ∀ u, m.p (m.left x) (vecMul u M.val) = 0)
    (k : ∀ u, m.p (m.right x) (vecMul u M.val) = 0) :
    simple x M ∈ m.weak := by
  obtain ⟨v,p⟩ := Extn.factor_ker m.testLine (m.evaluation (simple x M)) (by
    intro l a
    apply dot_tests
    intro u
    have b : m.B (vecMul u M.val) x ∈ LinearMap.ker m.project := by
      rw [LinearMap.mem_ker,m.project_at,h,k];rfl
    obtain ⟨c,d⟩ := m.project_kernel.ge b
    rw [m.pairing,← d]
    exact LinearMap.congr_fun a c)
  exact ⟨v,LinearMap.ext fun l => (p l).symm⟩

end Model

end Rank41.Ten

#print axioms Rank41.Ten.Model.weak_simple
#print axioms Rank41.Ten.Model.weak_dim
