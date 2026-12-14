import SevenCommon

/-! # Evaluation determines the quotient at a joint eigenline -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

variable {L : Submodule ℂ Mat4} {v : V}

/-- Every simultaneous eigenvector of a given weight is proportional to any one of them. -/
theorem line_eigen {x y' : X} (h : m.action.Eigen v x) (n : x ≠ 0)
    (k : m.action.Eigen v y') : ∃ c : ℂ, y' = c • x := by
  have t : m.trace x ≠ 0 := fun e => n (m.visible h e)
  let c := m.trace y' / m.trace x
  have z : m.action.Eigen v (y' - c • x) := by
    intro i
    rw [map_sub,map_smul,k i,h i,smul_sub,smul_comm c (v i)]
  exact ⟨c,sub_eq_zero.mp (m.visible z (by
    rw [map_sub,map_smul,smul_eq_mul,show c = m.trace y' / m.trace x from rfl,div_mul_cancel₀ _ t,sub_self]))⟩

theorem descend (full : FullColumn L) {x : X} (e : m.action.Eigen v x) (n : x ≠ 0)
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] (p : (X →ₗ[ℂ] L) →ₗ[ℂ] Z)
    (W : Submodule ℂ Z)
    (h : ∀ g ∈ LinearMap.ker (m.evaluation L), ∀ i, p (g.comp (m.stepAt v i)) ∈ W)
    {f : X →ₗ[ℂ] L} (a : f ∈ LinearMap.ker (m.evaluation L)) (b : f x = 0) :
    p f ∈ W := by
  apply m.divide_all full v Finset.univ (W.comap p) h a
  intro z q
  obtain ⟨c,rfl⟩ := m.line_eigen e n ((m.common_eigen v z).mp q)
  rw [map_smul,b,smul_zero]

end Model

end Rank41.Seven

#print axioms Rank41.Seven.Model.descend
