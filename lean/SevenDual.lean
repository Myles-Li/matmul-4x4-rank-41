import SevenDescent
import SevenRanks

/-! # A duality for commuting operators -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

theorem crosses {D : End ℂ X} (d : m.Central D) (a : V) (x : X) :
    D (m.T a x) = m.T a (D x) := by
  rw [m.expand_T,m.expand_T,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,d]

theorem trace_injective {D : End ℂ X} (d : m.Central D)
    (z : ∀ x, m.trace (D x) = 0) : D = 0 := by
  apply LinearMap.ext
  intro x
  apply m.trace_separates
  intro a b c
  simp only [← m.crosses d]
  exact z _

def operators (D : End ℂ X) : Submodule ℂ (End ℂ X) where
  carrier := {u | m.Central u ∧ ∀ x, u (D x) = D (u x)}
  zero_mem' := ⟨fun i x => (map_zero _).symm,fun x => (map_zero _).symm⟩
  add_mem' {u w} a b := by
    constructor
    · intro i x
      rw [LinearMap.add_apply,LinearMap.add_apply,a.1,b.1,map_add]
    intro x
    rw [LinearMap.add_apply,LinearMap.add_apply,a.2,b.2,map_add]
  smul_mem' c u a := by
    constructor
    · intro i x
      rw [LinearMap.smul_apply,LinearMap.smul_apply,a.1,map_smul]
    intro x
    rw [LinearMap.smul_apply,LinearMap.smul_apply,a.2,map_smul]

theorem op_size {D : End ℂ X} (d : m.Central D) :
    8 ≤ finrank ℂ (m.operators D) := by
  have h : (m.operators D).map (LinearMap.applyₗ m.z) = ⊤ := by
    apply m.generates
    · exact ⟨LinearMap.id,⟨fun _ _ => rfl,fun _ => rfl⟩,rfl⟩
    rintro b _ ⟨u,⟨h,l⟩,rfl⟩
    refine ⟨(m.T b).comp u,⟨?_,?_⟩,rfl⟩
    · intro i x
      rw [LinearMap.comp_apply,LinearMap.comp_apply,h]
      exact m.comm _ _ _
    intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,l,m.crosses d]
  have t := balance (m.operators D) (LinearMap.applyₗ m.z)
  change finrank ℂ ((m.operators D).map (LinearMap.applyₗ m.z)) + _ = _ at t
  rw [h,finrank_top,dimX] at t
  exact Nat.le.intro t

theorem dual_lift {D : End ℂ X} (d : m.Central D) (l : X →ₗ[ℂ] ℂ) :
    ∃ u ∈ m.operators D, ∀ x, m.trace (u x) = l x := by
  let a := ((LinearMap.llcomp ℂ X X ℂ) m.trace).domRestrict (m.operators D)
  have inj : Function.Injective a := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u e
    exact Subtype.ext (m.trace_injective u.property.1 (fun x => LinearMap.congr_fun e x))
  have su : Function.Surjective a := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,finrank_linearMap,dimX,finrank_self,mul_one,
      LinearMap.finrank_range_of_inj inj]
    exact m.op_size d
  obtain ⟨u,e⟩ := su l
  exact ⟨_,u.property,fun x => LinearMap.congr_fun e x⟩

end Model

end Rank41.Seven

#print axioms Rank41.Seven.Model.dual_lift
