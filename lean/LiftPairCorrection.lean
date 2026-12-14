import LiftPairMatch

/-! # Cancellation of the second component on the weak equations -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t} (m : Model d)


namespace Model

theorem weak_correction {x z : X} {M N : firstSlot r}
    (h : ∀ u, m.p (m.left x) (vecMul u M.val) = 0)
    (k : m.p (m.left z) = 0)
    (l : ∀ u, m.p (m.right x) (vecMul u M.val) = m.p (m.right z) (vecMul u N.val)) :
    simple x M + (-1:ℂ) • simple z N ∈ m.weak := by
  obtain ⟨v,p⟩ := Extn.factor_ker m.testLine (m.evaluation (simple x M + (-1:ℂ) • simple z N)) (by
    intro f a
    apply dot_tests
    intro u
    have b : m.B (vecMul u M.val) x - m.B (vecMul u N.val) z ∈ LinearMap.ker m.project := by
      have eq : m.project (m.B (vecMul u M.val) x) = m.project (m.B (vecMul u N.val) z) := by
        rw [m.project_at,m.project_at,h,k,l];rfl
      rw [LinearMap.mem_ker,sub_eq_add_neg,← neg_one_smul ℂ (m.B (vecMul u N.val) z),
        map_add,map_smul,eq]
      generalize m.project _ = w
      have q := add_smul (1 : ℂ) (-1) w
      rw [add_neg_cancel,zero_smul,one_smul] at q
      exact q.symm
    obtain ⟨c,j⟩ := m.project_kernel.ge b
    rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,dotProduct_add,dotProduct_smul,
      m.pairing,m.pairing,neg_one_smul,← sub_eq_add_neg,← map_sub,← j]
    exact LinearMap.congr_fun a c)
  exact ⟨v,LinearMap.ext fun f => (p f).symm⟩

def firstImage := m.physical.map (LinearMap.fst ℂ Mat4 Mat4)

theorem correct {T U Z : Tensor 40} (p : (T,U) ∈ d.secondMatch) (a : Z ∈ cut t d.j)
    {M N : firstSlot r} (h : ∀ u, T (vecMul u M.val) = 0)
    (l : ∀ u, U (vecMul u M.val) = Z (vecMul u N.val)) :
    blocks r.F M.val T ∈ m.firstImage := by
  obtain ⟨x,e⟩ := m.matched.ge p
  obtain ⟨z,f⟩ := m.matched.ge (d.vertical a)
  have c : m.p (m.left x) = T := congrArg Prod.fst e
  have b : m.p (m.right x) = U := congrArg Prod.snd e
  have k : m.p (m.left z) = 0 := congrArg Prod.fst f
  have v : m.p (m.right z) = Z := congrArg Prod.snd f
  have w := m.weak_correction (M := M) (N := N) (x := x)
    (by rw [c];exact h) k (by rw [b,v];exact l)
  refine ⟨_,⟨_,w,rfl⟩,?_⟩
  have u : blocks r.F N.val 0 = 0 := by
    ext i j
    exact congrFun (map_zero (readAt r.F N.val)) j
  rw [map_add,map_smul,neg_one_smul,← sub_eq_add_neg,m.readout_at,m.readout_at,c,k,u,map_sub]
  exact sub_zero _

end Model

end Rank41.Ten

#print axioms Rank41.Ten.Model.correct
