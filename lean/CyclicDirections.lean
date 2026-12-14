import CyclicRoot

/-! # First differences with a common eigenmap -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}

variable {r : Radial 40} {m : Model X y} {v : V}

namespace Root
variable (b : Root m v)

def direction : (Target X) →ₗ[ℂ] V where
  toFun g i := b.scalar g (m.stepAt v i m.z)
  map_add' g h := by
    funext i
    simp only [scalar,LinearMap.comp_apply,LinearMap.add_apply,map_add,Pi.add_apply]
  map_smul' a g := by
    funext i
    simp only [scalar,LinearMap.comp_apply,LinearMap.smul_apply,map_smul,Pi.smul_apply,
      RingHom.id_apply]

def Tangent (g : (Target X)) := ∀ i, ∃ c : ℂ, g.comp (m.stepAt v i) = c • b.h

theorem step {g : (Target X)} (t : b.Tangent g) (i : Fin 4) (x : X) :
    g (m.stepAt v i x) = b.direction g i • b.h x := by
  obtain ⟨c,h⟩ := t i
  have p (u : X) : g (m.stepAt v i u) = c • b.h u := LinearMap.congr_fun h u
  have d : b.direction g i = c := by
    change b.u ⬝ᵥ g (m.stepAt v i m.z) = c
    rw [p,dotProduct_smul,b.norm,smul_eq_mul,mul_one]
  rw [d,p]

theorem step_point {g : (Target X)} (t : b.Tangent g) (i : Fin 4) :
    m.dual.stepAt v i (b.point g) = b.direction g i • b.eta := by
  unfold eta point
  apply LinearMap.ext
  intro x
  rw [m.dual_step,LinearMap.smul_apply]
  change b.u ⬝ᵥ g (m.stepAt v i x) = b.direction g i • (b.u ⬝ᵥ b.h x)
  rw [b.step t,dotProduct_smul]

theorem ker_direction {g : (Target X)} (t : b.Tangent g) :
    b.direction g = 0 ↔ g ∈ Rows.single (m := m) v := by
  constructor
  · intro e i x
    have h := b.step t i x
    rw [e,Pi.zero_apply,zero_smul,m.step_eq,map_sub,map_smul,sub_eq_zero] at h
    exact h
  intro e
  funext i
  change b.u ⬝ᵥ g (m.stepAt v i m.z) = 0
  rw [m.step_eq,map_sub,e i,map_smul,sub_self,dotProduct_zero]

end Root

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Root.step_point
#print axioms Rank41.Cyclic.Root.ker_direction
