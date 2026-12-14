import SevenUpper

/-! # A presentation of the row equations by compatible tensors -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y}

/-- All the data needed to count the images of the physical blocks. -/
structure Presentation (r : Radial 40) (m : Model C y) where
  cov : r.Covered
  full : Model.FullColumn (firstSlot r)
  s : V →ₗ[ℂ] Datum 40
  u : X →ₗ[ℂ] Words 40
  carries : ∀ x, Carries r.F r.i r.j (s.comp (m.p x)) (u x)

def decodeAt (r : Radial 40) (s : Datum 40) : Mat4 →ₗ[ℂ] V :=
  (probe (LinearMap.proj 0)).comp
    ((out r.F).comp (Slc.act r.F (s.1 unit0)) - s.2 unit0)

theorem decodeAt_eq (s : Datum 40) (M : Mat4) :
    decodeAt r s M = decodeRow r.F M s := by
  rw [decodeAt,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.comp_apply,Slc.act_eq]
  rfl

namespace Presentation
variable (p : Presentation r m)

def response : Source r →ₗ[ℂ] Target where
  toFun f := ∑ i : Fin 4, (decodeAt r (p.s (axis i))).comp
    ((firstSlot r).subtype.comp (f.comp (m.action.op i)))
  map_add' f g := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.comp_apply,map_add,
      Finset.sum_add_distrib]
  map_smul' c f := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,map_smul,
      RingHom.id_apply,Finset.smul_sum]

theorem response_at (f : Source r) (x : X) :
    p.response f x = ∑ i : Fin 4, decodeAt r (p.s (axis i)) (f (m.action.op i x)).val := by
  change (∑ i : Fin 4, (decodeAt r (p.s (axis i))).comp
    ((firstSlot r).subtype.comp (f.comp (m.action.op i)))) x = _
  rw [LinearMap.sum_apply];rfl

theorem response_shift (i : Fin 4) (f : Source r) (x : X) :
    p.response f (m.action.op i x) = p.response (f.comp (m.action.op i)) x := by
  rw [p.response_at,p.response_at]
  exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.comp_apply,m.action.comm]

def field (i : Fin 40) := (LinearMap.proj i).comp p.u

def channel (i : Fin 40) := m.representative (p.field i)

theorem central (i : Fin 40) : m.Central (p.channel i) := m.rep_central _

end Presentation

end Rank41.Seven

#print axioms Rank41.Seven.Presentation.response_shift
