import SevenAtMostOne

/-! # Representing scalar functionals by vectors -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

def representative (l : X →ₗ[ℂ] ℂ) : End ℂ X :=
  (m.dual_lift (D := LinearMap.id) (fun _ _ => rfl) l).choose

theorem rep_central (l : X →ₗ[ℂ] ℂ) : m.Central (m.representative l) :=
  (m.dual_lift (D := LinearMap.id) (fun _ _ => rfl) l).choose_spec.1.1

theorem rep_trace (l : X →ₗ[ℂ] ℂ) (x : X) : m.trace (m.representative l x) = l x :=
  (m.dual_lift (D := LinearMap.id) (fun _ _ => rfl) l).choose_spec.2 x

theorem rep_unique {l : X →ₗ[ℂ] ℂ} {D : End ℂ X} (d : m.Central D)
    (e : ∀ x, m.trace (D x) = l x) : m.representative l = D := by
  apply sub_eq_zero.mp
  apply m.trace_injective
  · intro i x
    rw [LinearMap.sub_apply,LinearMap.sub_apply,m.rep_central l,d,map_sub]
  intro x
  rw [LinearMap.sub_apply,map_sub,e,m.rep_trace,sub_self]

def represent : (X →ₗ[ℂ] ℂ) →ₗ[ℂ] X where
  toFun l := m.representative l m.z
  map_add' l t := by
    have h : m.representative (l+t) = m.representative l + m.representative t := by
      apply m.rep_unique
      · intro i x
        rw [LinearMap.add_apply,LinearMap.add_apply,m.rep_central l,m.rep_central t,map_add]
      intro x
      rw [LinearMap.add_apply,map_add,m.rep_trace,m.rep_trace,LinearMap.add_apply]
    rw [h,LinearMap.add_apply]
  map_smul' a l := by
    have h : m.representative (a • l) = a • m.representative l := by
      apply m.rep_unique
      · intro i x
        rw [LinearMap.smul_apply,LinearMap.smul_apply,m.rep_central l,map_smul]
      intro x
      rw [LinearMap.smul_apply,map_smul,m.rep_trace,LinearMap.smul_apply]
    rw [h,LinearMap.smul_apply]
    rfl

theorem represent_inj : Function.Injective m.represent := by
  apply (injective_iff_map_eq_zero _).mpr
  intro l h
  have e : LinearMap.ker (m.representative l) = ⊤ := by
    apply m.generates h
    intro b x k
    apply LinearMap.mem_ker.mpr
    rw [m.crosses (m.rep_central l),LinearMap.mem_ker.mp k,map_zero]
  apply LinearMap.ext
  intro x
  rw [← m.rep_trace,LinearMap.ker_eq_top.mp e,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]

theorem represent_comp {D : End ℂ X} (d : m.Central D) (l : X →ₗ[ℂ] ℂ) :
    m.represent (l.comp D) = D (m.represent l) := by
  obtain ⟨u,⟨k,b⟩,t⟩ := m.dual_lift d l
  have a := m.rep_unique k t
  have h : m.representative (l.comp D) = D.comp u := by
    apply m.rep_unique
    · intro i x
      rw [LinearMap.comp_apply,LinearMap.comp_apply,k,d]
    intro x
    rw [LinearMap.comp_apply,← b,t,LinearMap.comp_apply]
  change m.representative _ m.z = D (m.representative _ m.z)
  rw [a,h];rfl

end Model

end Rank41.Seven

#print axioms Rank41.Seven.Model.represent_comp
#print axioms Rank41.Seven.Model.represent_inj
