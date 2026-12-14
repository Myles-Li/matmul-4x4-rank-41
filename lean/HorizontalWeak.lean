import HorizontalRepair

/-! # Lifting a horizontal input to the weak equations -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Model
variable (m : Model d)

theorem repair_weak {x z t : X} {M N P : firstSlot r}
    (h : ∀ u, m.p (m.left x) (vecMul u M.val) = 0)
    (k : m.p (m.left z) = 0) (j : m.p (m.left t) = 0)
    (l : ∀ u, m.p (m.right x) (vecMul u M.val) =
        m.p (m.right z) (vecMul u N.val) + m.p (m.right t) (vecMul u P.val)) :
    simple x M + (-1:ℂ) • (simple z N + simple t P) ∈ m.weak := by
  obtain ⟨v,p⟩ := Extn.factor_ker m.testLine
    (m.evaluation (simple x M + (-1:ℂ) • (simple z N + simple t P))) (by
    intro f a
    apply dot_tests
    intro u
    have b : m.B (vecMul u M.val) x - (m.B (vecMul u N.val) z + m.B (vecMul u P.val) t)
        ∈ LinearMap.ker m.project := by
      have eq : m.project (m.B (vecMul u M.val) x) =
          m.project (m.B (vecMul u N.val) z + m.B (vecMul u P.val) t) := by
        rw [map_add,m.project_at,m.project_at,m.project_at,h,k,j,l]
        simp only [LinearMap.zero_apply,Prod.mk_add_mk,add_zero]
      rw [LinearMap.mem_ker,sub_eq_add_neg,← neg_one_smul ℂ (_ + _),
        map_add,map_smul,eq]
      exact Twv.cancel_scalar _
    obtain ⟨c,j⟩ := m.project_kernel.ge b
    rw [map_add,map_smul,map_add,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.add_apply,
      dotProduct_add,dotProduct_smul,dotProduct_add,m.pairing,m.pairing,m.pairing,
      neg_one_smul,← sub_eq_add_neg,← map_add,← map_sub,← j]
    exact LinearMap.congr_fun a c)
  exact ⟨v,LinearMap.ext fun f => (p f).symm⟩

end Model

end Rank41.Ten

#print axioms Rank41.Ten.Model.repair_weak
