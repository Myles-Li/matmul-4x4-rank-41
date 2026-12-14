import CyclicDetector

/-! # Dimension count at a joint eigenline -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}

variable {r : Radial 40} {m : Model X y} {v : V}

namespace Rows
variable (w : Rows r m)

theorem weight_present (p : w.fiber v ≠ ⊥) :
    ∃ x, m.dual.action.Eigen v x ∧ x ≠ 0 := by
  obtain ⟨h,k,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p
  have a : h m.z ≠ 0 := fun e => n (single_zero k.2 e)
  obtain ⟨u,r⟩ := normalized_dot a
  refine ⟨(dotLeft u).comp h,?_,?_⟩
  · intro i
    apply LinearMap.ext
    intro x
    change u ⬝ᵥ h (m.action.op i x) = v i • (u ⬝ᵥ h x)
    rw [k.2 i x,dotProduct_smul]
  intro e
  have f : u ⬝ᵥ h m.z = 0 := LinearMap.congr_fun e m.z
  rw [dotProduct_comm,r] at f
  exact one_ne_zero f

def excess (x : Dual ℂ X) := (m.dual.solutions (firstSlot r) ⊓
  LinearMap.ker (Motion.testAt (firstSlot r) x)).map w.p

theorem count {x : Dual ℂ X} (h : m.dual.action.Eigen v x) (n : x ≠ 0) :
    finrank ℂ w.image + finrank ℂ (w.missing x) = 10 + finrank ℂ (w.excess x) := by
  have d := m.dual.solution_rank w.full h n
  rw [first_dim] at d
  let : AddCommGroup (firstSlot r) := Module.addCommMonoidToAddCommGroup ℂ
  have a := switch_rank (m.dual.solutions (firstSlot r)) w.p (Motion.testAt (firstSlot r) x)
  rw [show finrank ℂ ((m.dual.solutions (firstSlot r)).map (Motion.testAt (firstSlot r) x)) = 10
    from Nat.add_right_cancel d] at a
  exact a

theorem single_rank (v : V) (p : w.image ≤ single (m := m) v) :
    finrank ℂ w.image ≤ 1 := by
  have k : w.fiber v = w.image := inf_eq_left.mpr p
  by_cases n : w.fiber v = ⊥
  · rw [← k,n,finrank_bot];decide
  obtain ⟨x,h,t⟩ := w.weight_present n
  rw [← k]
  apply w.bound h t
  rw [k,Nat.add_comm,w.count h t]
  exact Nat.le_add_right _ _

end Rows

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Rows.single_rank
