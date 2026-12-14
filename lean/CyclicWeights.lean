import CyclicPure

/-! # Strict descent by shifting at a weight -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}

variable {r : Radial 40} {m : Model X y} {v : V}

namespace Rows
variable (w : Rows r m)

def weights : Set V := {v | w.fiber v ≠ ⊥}

theorem some_weight (a : w.image ≠ ⊥) : w.weights.Nonempty := by
  obtain ⟨v,h,k,n,e⟩ := m.onRows.eigen w.closed a
  have j : h ∈ w.fiber v := ⟨k,fun i x => LinearMap.congr_fun (e i) x⟩
  refine ⟨v,fun p => n ?_⟩
  rwa [show w.fiber v = ⊥ from p,Submodule.mem_bot] at j

theorem finite_weights : w.weights.Finite := by
  have h (v : w.weights) (i : Fin 4) : (m.dual.action.op i).HasEigenvalue (v.val i) := by
    obtain ⟨x,e,n⟩ := w.weight_present v.property
    exact End.hasEigenvalue_of_hasEigenvector (x := x) ⟨End.mem_eigenspace_iff.mpr (e i),n⟩
  let f : w.weights → ∀ i, (m.dual.action.op i).Eigenvalues := fun v i => ⟨_,h v i⟩
  exact Finite.of_injective f (fun a b e => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun e i)))

def diff (v : V) (i : Fin 4) := w.shift (m.step_central v i)

theorem diff_image (v : V) (i : Fin 4) :
    (w.diff v i).image = w.image.map (m.delta v i) := w.shifted _

theorem diff_le (v : V) (i : Fin 4) : (w.diff v i).image ≤ w.image := by
  rw [w.diff_image]
  rintro _ ⟨g,h,rfl⟩
  exact w.delta_mem _ _ h

theorem diff_lt (p : v ∈ w.weights) (i : Fin 4) :
    finrank ℂ (w.diff v i).image < finrank ℂ w.image := by
  have j : w.fiber v ≤ w.image ⊓ LinearMap.ker (m.delta v i) :=
    fun _ h => ⟨h.1,single_iff.mp h.2 i⟩
  have t := (positive_sub (show w.fiber v ≠ ⊥ from p)).trans_le (Submodule.finrank_mono j)
  rw [w.diff_image]
  exact (Nat.lt_add_of_pos_right t).trans_eq (balance _ _)

end Rows

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Rows.diff_lt
