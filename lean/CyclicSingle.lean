import CyclicRows

/-! # Evaluation at the cyclic vector on a joint eigenspace -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}

variable {r : Radial 40} {m : Model X y} {v : V}

namespace Rows
variable (w : Rows r m)

def single {m : Model X y} (v : V) : Submodule ℂ (Target X) where
  carrier := {h | ∀ i x, h (m.action.op i x) = v i • h x}
  zero_mem' _ _ := (smul_zero _).symm
  add_mem' {h k} a b i x := by rw [LinearMap.add_apply,LinearMap.add_apply,a,b,smul_add]
  smul_mem' c h a i x := by rw [LinearMap.smul_apply,LinearMap.smul_apply,a,smul_comm]

def fiber (v : V) := w.image ⊓ single (m := m) v

def output (v : V) := (w.fiber v).map (LinearMap.applyₗ m.z)

def missing (x : Dual ℂ X) := (m.dual.solutions (firstSlot r) ⊓ LinearMap.ker w.p).map
  (Motion.testAt (firstSlot r) x)

theorem single_zero {h : (Target X)} (l : h ∈ single (m := m) v) (k : h m.z = 0) : h = 0 := by
  have q : LinearMap.ker h = ⊤ := by
    apply m.generates k
    intro a x t
    apply LinearMap.mem_ker.mpr
    rw [m.expand_T,map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul,l i,show h x = 0 from t,smul_zero,smul_zero]
  exact LinearMap.ker_eq_top.mp q

theorem output_dim (v : V) : finrank ℂ (w.output v) = finrank ℂ (w.fiber v) := by
  have b := balance (w.fiber v) (LinearMap.applyₗ m.z)
  have z : w.fiber v ⊓ LinearMap.ker (LinearMap.applyₗ m.z) = ⊥ :=
    bot_unique (fun _ h => single_zero (m := m) h.1.2 h.2)
  rw [z,finrank_bot,add_zero] at b
  exact b

theorem single_unit {h : (Target X)} (l : h ∈ single (m := m) v) (n : h ≠ 0) :
    y ⬝ᵥ v = 1 := by
  have b : h m.z ≠ 0 := fun k => n (single_zero l k)
  have e : h (m.T y m.z) = (y ⬝ᵥ v) • h m.z := by
    rw [m.expand_T,map_sum,dotProduct,Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,l i,smul_smul]
  rw [m.unit] at e
  by_contra k
  exact b ((smul_eq_zero.mp (show (y ⬝ᵥ v - 1) • h m.z = 0 by
    rw [sub_smul,one_smul,← e,sub_self])).resolve_left (sub_ne_zero.mpr k))

end Rows

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Rows.output_dim
#print axioms Rank41.Cyclic.Rows.single_unit
