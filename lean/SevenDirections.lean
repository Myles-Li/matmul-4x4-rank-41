import SevenRoot

/-! # First derivatives at a common eigenvalue -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y} {v : V}

namespace Root
variable (b : Root m v)

def direction : Target →ₗ[ℂ] V where
  toFun g i := b.scalar g (m.stepAt v i m.z)
  map_add' g h := by
    funext i
    simp only [scalar,LinearMap.comp_apply,LinearMap.add_apply,map_add,Pi.add_apply]
  map_smul' a g := by
    funext i
    simp only [scalar,LinearMap.comp_apply,LinearMap.smul_apply,map_smul,Pi.smul_apply,
      RingHom.id_apply]

def Tangent (g : Target) := ∀ i, ∃ c : ℂ, g.comp (m.stepAt v i) = c • b.h

theorem step {g : Target} (t : b.Tangent g) (i : Fin 4) (x : X) :
    g (m.stepAt v i x) = b.direction g i • b.h x := by
  obtain ⟨c,h⟩ := t i
  have p (u : X) : g (m.stepAt v i u) = c • b.h u := LinearMap.congr_fun h u
  have d : b.direction g i = c := by
    change b.u ⬝ᵥ g (m.stepAt v i m.z) = c
    rw [p,dotProduct_smul,b.norm,smul_eq_mul,mul_one]
  rw [d,p]

theorem step_point {g : Target} (t : b.Tangent g) (i : Fin 4) :
    m.stepAt v i (b.point g) = b.direction g i • b.eta := by
  unfold eta point
  rw [← m.represent_comp (m.step_central _ _),← map_smul]
  apply congrArg m.represent
  apply LinearMap.ext
  intro x
  change b.u ⬝ᵥ g (m.stepAt v i x) = b.direction g i • (b.u ⬝ᵥ b.h x)
  rw [b.step t,dotProduct_smul]

theorem ker_direction {g : Target} (t : b.Tangent g) :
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

end Rank41.Seven

#print axioms Rank41.Seven.Root.ker_direction
#print axioms Rank41.Seven.Root.step_point
