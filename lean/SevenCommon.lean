import SevenDivide

/-! # The common eigenline detects the quotient by the shifted operators -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

def common (v : V) (I : Finset (Fin 4)) := ⨅ i ∈ I, LinearMap.ker (m.stepAt v i)

theorem common_iff (v : V) (I : Finset (Fin 4)) (x : X) :
    x ∈ m.common v I ↔ ∀ i ∈ I, m.stepAt v i x = 0 := by
  simp only [common,Submodule.mem_iInf,LinearMap.mem_ker]

theorem common_invariant (v : V) (I : Finset (Fin 4)) :
    m.action.Invariant (m.common v I) := by
  intro j x h
  apply (m.common_iff _ _ _).mpr
  intro i l
  rw [m.step_central v i j x,(m.common_iff _ _ _).mp h i l,map_zero]

theorem common_eigen (v : V) (x : X) :
    x ∈ m.common v Finset.univ ↔ m.action.Eigen v x := by
  simp only [common_iff,Finset.mem_univ,forall_true_left,step_eq,sub_eq_zero,Action.Eigen]

variable {L : Submodule ℂ Mat4}

theorem divide_all (full : FullColumn L) (v : V) (I : Finset (Fin 4))
    (W : Submodule ℂ (X →ₗ[ℂ] L))
    (parts : ∀ g ∈ LinearMap.ker (m.evaluation L), ∀ i, g.comp (m.stepAt v i) ∈ W)
    {f : X →ₗ[ℂ] L} (p : f ∈ LinearMap.ker (m.evaluation L))
    (q : ∀ x ∈ m.common v I, f x = 0) : f ∈ W := by
  let : AddCommGroup L := Module.addCommMonoidToAddCommGroup ℂ
  induction I using Finset.induction_on generalizing f with
  | empty =>
    have k : f = 0 := LinearMap.ext (fun x => q _ (by simp [common_iff]))
    rw [k]; exact W.zero_mem
  | @insert i I _ ih =>
    obtain ⟨g,h,a⟩ := m.divide full (m.step_central v i) (m.common_invariant v I) p (by
      intro x z e
      apply q
      rw [m.common_iff]
      intro j k
      rcases Finset.mem_insert.mp k with rfl|l
      · exact e
      exact (m.common_iff _ _ _).mp z _ l)
    have term : g.comp (m.stepAt v i) ∈ LinearMap.ker (m.evaluation L) := by
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro x
      rw [m.eval_shift (m.step_central v i),LinearMap.mem_ker.mp h]
      rfl
    have t := ih (f := f - g.comp (m.stepAt v i)) ((LinearMap.ker (m.evaluation L)).sub_mem p term)
      (fun x u => sub_eq_zero.mpr (a x u))
    exact (W.sub_mem_iff_left (parts g h i)).mp t

end Model

end Rank41.Seven

#print axioms Rank41.Seven.Model.common_eigen
#print axioms Rank41.Seven.Model.divide_all
