import SevenDetector

/-! # A single-weight image has at most one row -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y} {v : V}

namespace Rows
variable (w : Rows r m)

theorem weight_present (p : w.fiber v ≠ ⊥) :
    ∃ x, m.action.Eigen v x ∧ x ≠ 0 := by
  obtain ⟨h,k,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p
  have a : h m.z ≠ 0 := fun e => n (single_zero k.2 e)
  obtain ⟨u,r⟩ := normalized_dot a
  apply m.carries_eigen (D := LinearMap.id) (fun _ _ => rfl) ((dotLeft u).comp h)
    _ (a := m.z)
  · change u ⬝ᵥ h m.z ≠ 0
    rw [dotProduct_comm,r]
    exact one_ne_zero
  intro i x
  change u ⬝ᵥ h (m.action.op i x) = v i * (u ⬝ᵥ h x)
  rw [k.2 i x,dotProduct_smul,smul_eq_mul]

def excess (x : X) := (m.solutions (firstSlot r) ⊓
  LinearMap.ker (Model.testAt (firstSlot r) x)).map w.p

theorem count {x : X} (h : m.action.Eigen v x) (n : x ≠ 0) :
    finrank ℂ w.image + finrank ℂ (w.missing x) = 10 + finrank ℂ (w.excess x) := by
  have d := m.solution_rank w.full h n
  rw [first_dim] at d
  let : AddCommGroup (firstSlot r) := Module.addCommMonoidToAddCommGroup ℂ
  have a := switch_rank (m.solutions (firstSlot r)) w.p (Model.testAt (firstSlot r) x)
  rw [show finrank ℂ ((m.solutions (firstSlot r)).map (Model.testAt (firstSlot r) x)) = 10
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

end Rank41.Seven

#print axioms Rank41.Seven.Rows.count
#print axioms Rank41.Seven.Rows.single_rank
