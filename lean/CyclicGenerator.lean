import CyclicRanks

/-! # A cyclic vector and the joint eigenlines of the dual -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}


structure Model (X : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (y : V) extends Motion X y where
  z : X
  generates : ∀ {S : Submodule ℂ X}, z ∈ S → (∀ a, ∀ x ∈ S, T a x ∈ S) → S = ⊤

namespace Model
variable (m : Model X y) {v : V}

def trace : Dual ℂ X →ₗ[ℂ] ℂ := LinearMap.applyₗ m.z

theorem visible {x : Dual ℂ X} (h : m.dual.action.Eigen v x) (e : m.trace x = 0) : x = 0 := by
  apply LinearMap.ker_eq_top.mp
  apply m.generates e
  intro a t l
  have f := LinearMap.congr_fun (m.dual.eigen_at h a) t
  rw [LinearMap.smul_apply,show x t = 0 from l,smul_zero] at f
  exact f

theorem line_eigen {x y' : Dual ℂ X} (h : m.dual.action.Eigen v x) (n : x ≠ 0)
    (k : m.dual.action.Eigen v y') : ∃ c : ℂ, y' = c • x := by
  have t : m.trace x ≠ 0 := fun e => n (m.visible h e)
  let c := m.trace y' / m.trace x
  have z : m.dual.action.Eigen v (y' - c • x) := by
    intro i
    rw [map_sub,map_smul,k i,h i,smul_sub,smul_comm c (v i)]
  exact ⟨c,sub_eq_zero.mp (m.visible z (by
    rw [map_sub,map_smul,smul_eq_mul,show c = m.trace y' / m.trace x from rfl,
      div_mul_cancel₀ _ t,sub_self]))⟩

def Balanced (C : X →ₗ[ℂ] Dual ℂ X) :=
  ∀ i x, C (m.action.op i x) = m.dual.action.op i (C x)

theorem crosses {C : X →ₗ[ℂ] Dual ℂ X} (p : m.Balanced C) (a : V) (x u : X) :
    C (m.T a x) u = C x (m.T a u) := by
  rw [m.toMotion.expand_T,m.toMotion.expand_T,map_sum,map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,LinearMap.smul_apply,p];rfl

end Model

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Model.line_eigen
#print axioms Rank41.Cyclic.Model.crosses
