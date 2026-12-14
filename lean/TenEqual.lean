import TenLower

/-! # Two consecutive contractions are isomorphisms -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


variable {X : Type} [AddCommMonoid X] [Module ℂ X]

def contract (S : Submodule ℂ (V →ₗ[ℂ] X)) (b : V) : prolong S →ₗ[ℂ] S :=
  ((LinearMap.applyₗ b).domRestrict (prolong S)).codRestrict S fun f => f.property.1 b

theorem contract_inj {S : Submodule ℂ (V →ₗ[ℂ] X)} {y : V}
    (z : ∀ f ∈ prolong S, f y = 0 → f = 0) : Function.Injective (contract S y) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥(prolong S))
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥S)
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  exact Subtype.ext (z f.val f.property (congrArg Subtype.val h))

theorem finite_part [Module.Finite ℂ X] (S : Submodule ℂ X) : Module.Finite ℂ S := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  infer_instance

namespace Chart
variable (d : Chart t)
include d

theorem contraction_ranks : finrank ℂ (third t) = 12 ∧
    Function.Bijective (contract (third t) r.y) ∧ Function.Bijective (contract (fourth t) r.y) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  let _ := tensor_finite (n := 40)
  let _ := finite_VHom (X := Tensor 40)
  let _ := finite_VHom (X := V →ₗ[ℂ] Tensor 40)
  let _ := finite_VHom (X := V →ₗ[ℂ] V →ₗ[ℂ] Tensor 40)
  let _ := finite_part (third t)
  let _ := finite_part (fourth t)
  let _ := finite_part (fifth t)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥(third t))
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥(fourth t))
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥(fifth t))
  have u : Function.Injective (contract (third t) r.y) :=
    contract_inj fun _ => d.fourth_zero
  have v : Function.Injective (contract (fourth t) r.y) :=
    contract_inj fun _ => d.fifth_zero
  have l : finrank ℂ (fourth t) ≤ finrank ℂ (third t) :=
    LinearMap.finrank_le_finrank_of_injective u
  have m : finrank ℂ (fifth t) ≤ finrank ℂ (fourth t) :=
    LinearMap.finrank_le_finrank_of_injective v
  have h := d.lower
  have k := d.third_bound
  have a : finrank ℂ (third t) ≤ finrank ℂ (fourth t) := by omega
  have b : finrank ℂ (fourth t) ≤ finrank ℂ (fifth t) := by omega
  exact ⟨by omega,⟨u,onto_monoid u a⟩,⟨v,onto_monoid v b⟩⟩

theorem third_onto : atPoint (third t) r.y = t.pool := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  let _ := tensor_finite (n := 40)
  let _ := finite_VHom (X := Tensor 40)
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,h,rfl⟩
    exact h.1 r.y
  have h := balance (third t) (LinearMap.applyₗ r.y)
  have b := d.edge_dim
  rw [d.contraction_ranks.1] at h
  rw [d.size]
  change finrank ℂ (atPoint (third t) r.y) + finrank ℂ (central t.pool r.y) = 12 at h
  omega

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.contraction_ranks
#print axioms Rank41.Ten.Chart.third_onto
