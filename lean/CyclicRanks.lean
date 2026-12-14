import CyclicLift

/-! # The full space of evaluations at a common eigenvector -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}

namespace Motion
variable (m : Motion X y)

variable {L : Submodule ℂ Mat4}

theorem eval_at (full : Seven.Model.FullColumn L) {x : X} {z : V} (e : m.action.Eigen z x)
    (n : x ≠ 0) {M : L} (h : M.val *ᵥ z = 0) :
    ∃ f ∈ LinearMap.ker (m.evaluation L), f x = M := by
  obtain ⟨l,nl,-⟩ := Submodule.exists_le_ker_of_notMem
    (show x ∉ (⊥ : Submodule ℂ X) from n)
  let w := l.smulRight ((l x)⁻¹ • M)
  have wx : w x = M := smul_inv_smul₀ nl M
  have p : m.action.Invariant (Submodule.span ℂ {x}) := by
    intro i v hv
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul,e i]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  obtain ⟨f,k,j⟩ := m.extend_solution full 0 _ p w (by
    intro v hv
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul,local_eval _ _ e,wx,h,smul_zero];rfl)
  exact ⟨f,k,(j _ (Submodule.mem_span_singleton_self _)).trans wx⟩

abbrev solutions (L : Submodule ℂ Mat4) := LinearMap.ker (m.evaluation L)

def testAt (L : Submodule ℂ Mat4) (x : X) : (X →ₗ[ℂ] L) →ₗ[ℂ] Mat4 :=
  L.subtype.comp (LinearMap.applyₗ x)

theorem solution_rank {v : V} (full : Seven.Model.FullColumn L) {x : X} (e : m.action.Eigen v x) (n : x ≠ 0) :
    finrank ℂ ((m.solutions L).map (testAt L x)) + 4 = finrank ℂ L := by
  have nv : v ≠ 0 := by
    intro z
    have a := m.eigen_at e y
    rw [m.unit,z,dotProduct_zero,zero_smul] at a
    exact n a
  have eq : (m.solutions L).map (testAt L x) =
      (LinearMap.ker ((atCol v).domRestrict L)).map L.subtype := by
    apply le_antisymm
    · rintro _ ⟨f,k,rfl⟩
      refine ⟨f x,?_,rfl⟩
      change (f x).val *ᵥ v = 0
      rw [← m.local_eval f e,LinearMap.mem_ker.mp k];rfl
    rintro _ ⟨M,u,rfl⟩
    obtain ⟨f,b,h⟩ := m.eval_at full e n (M := M) u
    exact ⟨f,b,congrArg Subtype.val h⟩
  have a := ((atCol v).domRestrict L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective ((atCol v).domRestrict L) from
    full v nv),finrank_top,dimV] at a
  rw [eq,Submodule.finrank_map_subtype_eq,Nat.add_comm]
  exact a

end Motion

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Motion.solution_rank
