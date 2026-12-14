import TenLowering

/-! # Lifting an encoding to the next degree -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


variable {X : Type} [AddCommMonoid X] [Module ℂ X] {n : ℕ}

def extend (D : FormsDual n →ₗ[ℂ] X) : FormsDual (n+1) →ₗ[ℂ] V →ₗ[ℂ] X :=
  { toFun := fun f => D.comp (down n f)
    map_add' := fun f g => LinearMap.ext fun a => by
      simp only [LinearMap.comp_apply,map_add,LinearMap.add_apply]
    map_smul' := fun c f => LinearMap.ext fun a => by
      simp only [LinearMap.comp_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply] }

theorem extend_at (D : FormsDual n →ₗ[ℂ] X) (f : FormsDual (n+1)) (a : V) :
    extend D f a = D (down n f a) := rfl

structure Encoding (e : Equations) (n : ℕ) (S : Submodule ℂ (V →ₗ[ℂ] X))
    (D : FormsDual (n+1) →ₗ[ℂ] X) : Prop where
  into : ∀ f ∈ e.solutions n, extend D f ∈ S
  faith : ∀ f ∈ e.solutions n, extend D f = 0 → f = 0

namespace Encoding
variable {e : Equations} {S : Submodule ℂ (V →ₗ[ℂ] X)} {D : FormsDual (n+1) →ₗ[ℂ] X}

theorem step (h : Encoding e n S D) :
    Encoding e (n+1) (prolong S) (extend D) where
  into f m := ⟨fun a => h.into _ (e.down_solution m a),fun a b => by
    rw [extend_at,extend_at,extend_at,extend_at,down_swap]⟩
  faith f m k := by
    apply down_inj (n+2)
    rw [map_zero]
    exact LinearMap.ext fun a => h.faith _ (e.down_solution m a) (LinearMap.congr_fun k a)

theorem le [Module.Finite ℂ X] (h : Encoding e n S D) :
    finrank ℂ (e.solutions n) ≤ finrank ℂ S := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  let M : e.solutions n →ₗ[ℂ] S :=
    ((extend D).comp (e.solutions n).subtype).codRestrict S fun f => h.into _ f.property
  have i : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f z
    exact Subtype.ext (h.faith _ f.property (congrArg Subtype.val z))
  exact LinearMap.finrank_le_finrank_of_injective i

theorem lower {D : FormsDual 1 →ₗ[ℂ] Datum 40} (h : Encoding e 0 t.pool D)
    (g : e.Good) : 12 ≤ finrank ℂ (fifth t) := by
  let _ := tensor_finite (n := 40)
  let _ := finite_VHom (X := Tensor 40)
  let _ := finite_VHom (X := V →ₗ[ℂ] Tensor 40)
  exact (e.twelve g).trans h.step.step.step.le

end Encoding

end Rank41.Ten

#print axioms Rank41.Ten.Encoding.step
#print axioms Rank41.Ten.Encoding.lower
