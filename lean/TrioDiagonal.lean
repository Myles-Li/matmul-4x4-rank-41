import TrioMinor

/-! # Diagonal coordinates for the two exceptional evaluations -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}

namespace Trio
variable (a : Trio r s h k)


def f := a.l₀.comp ((evalRow r.A a.z).prod (evalRow r.N a.z))
def g := a.l₁.comp ((evalRow r.A a.w).prod (evalRow r.N a.w))
def R := a.l₀.comp (tests r)
def S := a.l₁.comp (tests r)

theorem crossed {x : V} {c b : ℂ} (m : (x,c • x) ∈ center r h k)
    {l : Duo →ₗ[ℂ] ℂ} (e : Eigen a.L l b) (n : b ≠ c) (v : V) :
    l (responses r x v) = 0 := by
  have p : a.L (responses r x v) = responses r (c • x) v := a.action ⟨_,m⟩ v
  have q := e.2 (responses r x v)
  rw [p,show responses r (c • x) v = c • responses r x v by
    unfold responses;rw [smul_vecMulVec,map_smul,map_smul,Prod.smul_mk],map_smul,smul_eq_mul] at q
  exact by_contra fun t => n (mul_right_cancel₀ t q.symm)

theorem eigen_basis : Function.Bijective (a.l₀.prod a.l₁) := by
  suffices p : Function.Surjective (a.l₀.prod a.l₁) from
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr p,p⟩
  have u : ∃ v, a.l₀ v ≠ 0 := by
    by_contra! t
    exact a.eig₀.1 (LinearMap.ext t)
  obtain ⟨v,p⟩ := u
  have j : ∃ x, a.l₀ x = 0 ∧ a.l₁ x ≠ 0 := by
    by_contra! m
    obtain ⟨b,t⟩ := Pivot.proportional m
    have n : b ≠ 0 := fun y => a.eig₁.1 (LinearMap.ext fun w =>
      (t w).trans (by rw [y,zero_mul];rfl))
    have g := a.eig₁.2 v
    rw [t,a.eig₀.2,t,mul_left_comm] at g
    exact a.diff (mul_right_cancel₀ (mul_ne_zero n p) g)
  obtain ⟨x,y,t⟩ := j
  rintro ⟨c,d⟩
  let b := c / a.l₀ v
  refine ⟨b • v + ((d - b * a.l₁ v) / a.l₁ x) • x,Prod.ext ?_ ?_⟩
  · change a.l₀ _ = c
    rw [map_add,map_smul,map_smul,y,smul_zero,add_zero,smul_eq_mul,div_mul_cancel₀ _ p]
  change a.l₁ _ = d
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,div_mul_cancel₀ _ t,add_sub_cancel]

theorem full : Function.Surjective (a.R.prod a.S) := by
  obtain ⟨u,v,p⟩ := a.front.row
  exact a.eigen_basis.2.comp (show Function.Surjective (tests r) from p.onto)

theorem base : a.R r.y = 0 ∧ a.S r.y = 0 := by
  have e : tests r r.y = 0 := Prod.ext r.g.ax r.g.nx
  exact ⟨by rw [R,LinearMap.comp_apply,e,map_zero],by rw [S,LinearMap.comp_apply,e,map_zero]⟩

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Trio.crossed
#print axioms Rank41.Radial.Quint.Trio.eigen_basis
#print axioms Rank41.Radial.Quint.Trio.full
