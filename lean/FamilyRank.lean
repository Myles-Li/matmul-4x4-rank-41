import RankControl

/-! # Rank estimates for a family of maps -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence


variable {A B : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] {ι : Type} [Fintype ι]

def collect (f : ι → A →ₗ[ℂ] B) : A →ₗ[ℂ] (∀ i, LinearMap.range (f i)) :=
  LinearMap.pi fun i => (f i).rangeRestrict

theorem rk_collect (f : ι → A →ₗ[ℂ] B) :
    rk (collect f) ≤ ∑ i, rk (f i) := by
  have a := Submodule.finrank_le (LinearMap.range (collect f))
  rw [finrank_pi_fintype] at a
  exact a

theorem rk_total (f : ι → A →ₗ[ℂ] B) : rk (∑ i, f i) ≤ ∑ i, rk (f i) := by
  apply le_trans _ (rk_collect f)
  apply rk_mono
  intro x hx
  rw [LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => congrArg (fun b : LinearMap.range (f i) => b.val)
    (congrFun hx i)

theorem rk_single (f : A →ₗ[ℂ] ℂ) (b : B) : rk (f.smulRight b) ≤ 1 := by
  have r : rk (f.smulRight b) ≤ rk f := by
    apply rk_mono
    intro x hx
    rw [LinearMap.smulRight_apply,hx,zero_smul]
  exact r.trans ((Submodule.finrank_le (LinearMap.range f)).trans (finrank_self ℂ).le)

end Rank41

#print axioms Rank41.rk_collect
#print axioms Rank41.rk_total
