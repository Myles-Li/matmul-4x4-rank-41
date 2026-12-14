import SevenUpper

/-! # Commuting operators and their contragredient action -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] {y : V}


structure Motion (X : Type) [AddCommGroup X] [Module ℂ X] (y : V) where
  T : V →ₗ[ℂ] End ℂ X
  unit : ∀ x, T y x = x
  comm : ∀ a b x, T a (T b x) = T b (T a x)

namespace Motion
variable (m : Motion X y)

def action : Action X where
  op i := m.T (axis i)
  comm _ _ x := m.comm _ _ x

theorem expand_T (x : X) (a : V) :
    m.T a x = ∑ i : Fin 4, a i • m.action.op i x := by
  conv_lhs => rw [← coord_sum a,map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,LinearMap.smul_apply];rfl

theorem invariant {S : Submodule ℂ X} (h : m.action.Invariant S) (a : V)
    {x : X} (p : x ∈ S) : m.T a x ∈ S := by
  rw [m.expand_T]
  exact S.sum_mem (fun i _ => S.smul_mem _ (h _ _ p))

theorem mod_action {S : Submodule ℂ X} {x : X} {z : V}
    (h : ∀ i, m.action.op i x - z i • x ∈ S) (a : V) :
    m.T a x - (a ⬝ᵥ z) • x ∈ S := by
  rw [m.expand_T,dotProduct,Finset.sum_smul,← Finset.sum_sub_distrib]
  apply S.sum_mem
  intro i _
  rw [← smul_smul,← smul_sub]
  exact S.smul_mem _ (h _)

theorem normalized {S : Submodule ℂ X} {x : X} {z : V} (n : x ∉ S)
    (h : ∀ i, m.action.op i x - z i • x ∈ S) : y ⬝ᵥ z = 1 := by
  have v := m.mod_action h y
  rw [m.unit] at v
  have p : (1 - y ⬝ᵥ z) • x ∈ S := by rw [sub_smul,one_smul]; exact v
  by_contra e
  exact n ((S.smul_mem_iff (sub_ne_zero.mpr (Ne.symm e))).mp p)

theorem eigen_at {x : X} {z : V} (h : m.action.Eigen z x) (a : V) :
    m.T a x = (a ⬝ᵥ z) • x := by
  rw [m.expand_T,dotProduct,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [h i,smul_smul]


def Central (D : End ℂ X) := ∀ i x, D (m.action.op i x) = m.action.op i (D x)

def stepAt (z : V) (i : Fin 4) := m.action.op i - z i • LinearMap.id

theorem step_eq (z : V) (i : Fin 4) (x : X) :
    m.stepAt z i x = m.action.op i x - z i • x := rfl

theorem step_central (z : V) (i : Fin 4) : m.Central (m.stepAt z i) := by
  intro j x
  rw [step_eq,step_eq,map_sub,map_smul,m.action.comm]


def dual : Motion (Dual ℂ X) y where
  T :=
    { toFun a := (m.T a).dualMap
      map_add' := by
        intro a b
        refine LinearMap.ext fun l => LinearMap.ext fun x => ?_
        change l (m.T (a+b) x) = l (m.T a x) + l (m.T b x)
        rw [map_add,LinearMap.add_apply,map_add]
      map_smul' := by
        intro c a
        refine LinearMap.ext fun l => LinearMap.ext fun x => ?_
        change l (m.T (c • a) x) = c • l (m.T a x)
        rw [map_smul,LinearMap.smul_apply,map_smul] }
  unit l := LinearMap.ext fun x => congrArg l (m.unit x)
  comm a b l := LinearMap.ext fun x => congrArg l (m.comm b a x)

theorem dual_at (a : V) (l : Dual ℂ X) (x : X) : m.dual.T a l x = l (m.T a x) := rfl

theorem dual_step (v : V) (i : Fin 4) (l : Dual ℂ X) (x : X) :
    m.dual.stepAt v i l x = l (m.stepAt v i x) := by
  rw [m.step_eq,map_sub,map_smul]
  rfl

end Motion

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Motion.dual_step
#print axioms Rank41.Cyclic.Motion.normalized
