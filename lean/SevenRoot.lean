import SevenRepresent

/-! # A normalized common eigenmap -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

/-- An eigenmap together with one functional normalized on its value at the generator. -/
structure Root (m : Model C y) (v : V) where
  h : Target
  pure : h ∈ Rows.single (m := m) v
  u : V
  norm : u ⬝ᵥ h m.z = 1

variable {r : Radial 40} {m : Model C y} {v : V}

namespace Root
variable (b : Root m v)

def scalar (g : Target) : X →ₗ[ℂ] ℂ := (dotLeft b.u).comp g

def point (g : Target) := m.represent (b.scalar g)

def eta := b.point b.h

theorem nonzero : b.h m.z ≠ 0 := by
  have t := b.norm
  intro e
  rw [e,dotProduct_zero] at t
  exact zero_ne_one t

theorem nz : b.eta ≠ 0 := by
  intro e
  have l : b.scalar b.h = 0 := m.represent_inj (e.trans (map_zero _).symm)
  have h : b.scalar b.h m.z = 1 := b.norm
  rw [l,LinearMap.zero_apply] at h
  exact zero_ne_one h

theorem scalar_at (i : Fin 4) (x : X) :
    b.scalar b.h (m.action.op i x) = v i • b.scalar b.h x := by
  change b.u ⬝ᵥ b.h (m.action.op i x) = _
  rw [b.pure i,dotProduct_smul]
  rfl

theorem eigen : m.action.Eigen v b.eta := by
  intro i
  change m.action.op i (m.represent (b.scalar b.h)) = v i • m.represent (b.scalar b.h)
  rw [← m.represent_comp (D := m.action.op i) (m.action.comm i),← map_smul]
  exact congrArg m.represent (LinearMap.ext (b.scalar_at i))

theorem value (x : X) : b.h x = b.scalar b.h x • b.h m.z := by
  let g := (b.scalar b.h).smulRight (b.h m.z)
  have p : g ∈ Rows.single (m := m) v := by
    intro i a
    change b.scalar b.h (m.action.op i a) • b.h m.z = v i • (b.scalar b.h a • b.h m.z)
    rw [b.scalar_at,smul_assoc]
  have l : b.h - g = 0 := by
    apply Rows.single_zero ((Rows.single (m := m) v).sub_mem b.pure p)
    rw [LinearMap.sub_apply]
    change b.h m.z - b.scalar b.h m.z • b.h m.z = 0
    rw [show b.scalar b.h m.z = 1 from b.norm,one_smul,sub_self]
  exact LinearMap.congr_fun (sub_eq_zero.mp l) x

end Root

end Rank41.Seven

#print axioms Rank41.Seven.Root.eigen
#print axioms Rank41.Seven.Root.value
