import TwvUnstable

/-! # The local net of symmetric forms and its cubic prolongations -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

/-- A seven-dimensional system and a hyperplane without a rank-one member. -/
structure Net (C : Submodule ℂ (End ℂ V)) (y : V) : Prop where
  ny : y ≠ 0
  dim : finrank ℂ C = 7
  sym : ∀ T ∈ C, Sym T
  full : atPoint C y = ⊤
  avoids : ∀ T ∈ C, T ≠ 0 → T y = 0 → 2 ≤ rk T

def localSpace (C : Submodule ℂ (End ℂ V)) (y : V) :=
  C ⊓ LinearMap.ker (LinearMap.applyₗ y)

theorem Net.local_dim (g : Net C y) : finrank ℂ (localSpace C y) = 3 := by
  have u := balance C (LinearMap.applyₗ y)
  change finrank ℂ (atPoint C y) + finrank ℂ (localSpace C y) = _ at u
  rw [g.full,finrank_top,dimV,g.dim] at u
  exact Nat.add_left_cancel u

def cubic (C : Submodule ℂ (End ℂ V)) : Submodule ℂ (V →ₗ[ℂ] End ℂ V) where
  carrier := {f | (∀ a, f a ∈ C) ∧ ∀ a b, f a b = f b a}
  zero_mem' := ⟨fun _ => C.zero_mem,fun _ _ => rfl⟩
  add_mem' {f g} h k := ⟨fun a => C.add_mem (h.1 a) (k.1 a),
    fun a b => by simp only [LinearMap.add_apply,h.2 a b,k.2 a b]⟩
  smul_mem' c f h := ⟨fun a => C.smul_mem _ (h.1 a),
    fun a b => by simp only [LinearMap.smul_apply,h.2 a b]⟩

def center (C : Submodule ℂ (End ℂ V)) (y : V) :=
  cubic C ⊓ LinearMap.ker (LinearMap.applyₗ y)

theorem centered {f : V →ₗ[ℂ] End ℂ V} (h : f ∈ center C y) :
    f ∈ cubic C ∧ f y = 0 := h

theorem supported {f : V →ₗ[ℂ] End ℂ V} (h : f ∈ center C y) :
    LinearMap.range f ≤ localSpace C y := by
  rintro _ ⟨v,rfl⟩
  have w : f y = 0 := h.2
  exact ⟨h.1.1 _,show f v y = 0 by rw [h.1.2,w];rfl⟩

end Rank41.Seven

#print axioms Rank41.Seven.Net.local_dim
#print axioms Rank41.Seven.supported
