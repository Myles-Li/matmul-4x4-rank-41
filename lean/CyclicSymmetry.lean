import CyclicGenerator

/-! # A balanced bilinear form on a cyclic module is symmetric -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}


namespace Model
variable (m : Model X y) {C : X →ₗ[ℂ] Dual ℂ X}

theorem swap_generator (p : m.Balanced C) (x : X) : C x m.z = C m.z x := by
  let S : Submodule ℂ (End ℂ X) :=
    { carrier := {D | (∀ a x, D (m.T a x) = m.T a (D x)) ∧ (∀ x u, C (D x) u = C x (D u))}
      zero_mem' := ⟨by simp,by simp⟩
      add_mem' := by
        rintro D E ⟨a,b⟩ ⟨c,d⟩
        exact ⟨fun t x => by simp only [LinearMap.add_apply,a,c,map_add],
          fun x u => by simp only [LinearMap.add_apply,map_add,b,d]⟩
      smul_mem' := by
        rintro c D ⟨a,b⟩
        exact ⟨fun t x => by simp only [LinearMap.smul_apply,a,map_smul],
          fun x u => by simp only [LinearMap.smul_apply,map_smul,b]⟩ }
  have g : S.map (LinearMap.applyₗ m.z) = ⊤ := by
    apply m.generates
    · exact ⟨LinearMap.id,⟨fun _ _ => rfl,fun _ _ => rfl⟩,rfl⟩
    rintro a _ ⟨D,⟨c,h⟩,rfl⟩
    refine ⟨(m.T a).comp D,⟨?_,?_⟩,rfl⟩
    · intro t v
      rw [LinearMap.comp_apply,LinearMap.comp_apply,c,m.comm]
    intro u v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,m.crosses p,h,c]
  obtain ⟨D,⟨_,q⟩,e⟩ := (show x ∈ S.map (LinearMap.applyₗ m.z) by rw [g];trivial)
  rw [← e]
  exact q _ _

theorem symmetric (p : m.Balanced C) (x u : X) : C x u = C u x := by
  have h : LinearMap.ker (C-C.flip) = ⊤ := by
    apply m.generates
    · exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr
        (LinearMap.ext fun a => (m.swap_generator p a).symm))
    intro a w e
    have k : C w = C.flip w := sub_eq_zero.mp (LinearMap.mem_ker.mp e)
    refine LinearMap.mem_ker.mpr (sub_eq_zero.mpr (LinearMap.ext fun b => ?_))
    change C (m.T a w) b = C b (m.T a w)
    rw [m.crosses p,← m.crosses p a b w,k]
    rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun
    (sub_eq_zero.mp (LinearMap.ker_eq_top.mp h)) x) u

theorem transfer (p : m.Balanced C) (l : Dual ℂ (Dual ℂ X)) :
    l.comp C ∈ LinearMap.range C := by
  obtain ⟨x,rfl⟩ := (Module.evalEquiv ℂ X).surjective l
  exact ⟨x,LinearMap.ext (m.symmetric p x)⟩

end Model

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Model.symmetric
#print axioms Rank41.Cyclic.Model.transfer
