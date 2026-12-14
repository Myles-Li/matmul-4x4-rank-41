import TenNoFourth

/-! # Symmetric prolongation and its first kernel -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


variable {X : Type} [AddCommMonoid X] [Module ℂ X]

def prolong (S : Submodule ℂ (V →ₗ[ℂ] X)) : Submodule ℂ (V →ₗ[ℂ] V →ₗ[ℂ] X) where
  carrier := {f | (∀ a, f a ∈ S) ∧ ∀ a b, f a b = f b a}
  zero_mem' := ⟨fun _ => S.zero_mem,fun _ _ => rfl⟩
  add_mem' {f g} h k := ⟨fun a => S.add_mem (h.1 a) (k.1 a),
    fun a b => by simp only [LinearMap.add_apply,h.2 a b,k.2 a b]⟩
  smul_mem' c f h := ⟨fun a => S.smul_mem _ (h.1 a),
    fun a b => by simp only [LinearMap.smul_apply,h.2 a b]⟩

def central (S : Submodule ℂ (V →ₗ[ℂ] X)) (y : V) :=
  prolong S ⊓ LinearMap.ker (LinearMap.applyₗ y)

theorem central_at {S : Submodule ℂ (V →ₗ[ℂ] X)} {y : V}
    {f : V →ₗ[ℂ] V →ₗ[ℂ] X} (h : f ∈ central S y) (a : V) :
    f a ∈ S ∧ f a y = 0 := by
  have e : f y = 0 := h.2
  exact ⟨h.1.1 a,by rw [h.1.2,e];rfl⟩

abbrev third (t : Twv.Frame r) := prolong t.pool
abbrev fourth (t : Twv.Frame r) := prolong (third t)
abbrev fifth (t : Twv.Frame r) := prolong (fourth t)

namespace System
variable (g : System t)
include g

theorem first_center {f : V →ₗ[ℂ] Tensor 40} (h : f ∈ central t.pool r.y) :
    ∃ u : r.pairSpace, (∀ c d, t.comm c d u = 0) ∧
      ∀ c a, f c a = t.base (t.A a (t.A c u)) := by
  have e (c : V) : ∃ v, t.field v = f c := by
    obtain ⟨p,q⟩ := central_at h c
    exact t.exact_field g.two ((t.pool_iff _).mp p).1 q
  obtain ⟨u,k⟩ := e t.b
  have eq (c a : V) : f c a = t.base (t.A a (t.A c u)) := by
    obtain ⟨v,m⟩ := e c
    have j : v = t.A c u := t.base_inj (by
      rw [← t.field_b v,m,h.1.2,← k,t.field_eq])
    rw [← m,t.field_eq,j]
  refine ⟨u,?_,eq⟩
  intro c d
  rw [t.comm_apply,sub_eq_zero]
  exact t.base_inj (by rw [← eq,← eq,h.1.2])

end System

end Rank41.Ten

#print axioms Rank41.Ten.System.first_center
