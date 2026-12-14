import SevenRemainder

/-! # The row equation on elementary maps -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

def assembleAt (x : X) : Target →ₗ[ℂ] Mat4 where
  toFun g := m.assembled g x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Model

variable {r : Radial 40} {m : Model C y}

namespace Presentation
variable (p : Presentation r m)

def left (i : Fin 40) (x : X) : Source r →ₗ[ℂ] ℂ :=
  (r.F.left i).comp (Model.testAt (firstSlot r) (p.channel i x))

def right (i : Fin 40) (x : X) : Source r →ₗ[ℂ] ℂ :=
  (r.F.right i).comp ((m.assembleAt x).comp p.response) +
    (LinearMap.proj i).comp ((p.remainder x).comp (m.evaluation (firstSlot r)))

theorem atomic (i : Fin 40) (off : i ∉ r.I) (x : X) (l : X →ₗ[ℂ] ℂ) (M : firstSlot r) :
    p.left i x (l.smulRight M) = p.right i x (l.smulRight M) := by
  change r.F.left i ((l.smulRight M) (p.channel i x)).val =
    r.F.right i (m.assembled (p.response (l.smulRight M)) x) +
      p.remainder x (m.evaluation _ (l.smulRight M)) i
  rw [p.assembled_atom,p.remainder_atom,LinearMap.smulRight_apply,Submodule.coe_smul,map_smul,
    channel,m.channel_eq,smul_eq_mul,mul_comm]
  have e : ¬(i = r.i ∨ i = r.j) := fun a => off (r.ij_subset (by simpa using a))
  have h := congrFun (p.carries (m.representative l x) M.val (first_iff.mp M.property)) i
  rw [Pi.add_apply,ev,if_neg e] at h
  exact h

end Presentation

end Rank41.Seven

#print axioms Rank41.Seven.Presentation.atomic
