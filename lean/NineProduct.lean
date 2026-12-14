import NineRealize

/-! # Multiplication in the cyclic module -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


namespace Model
variable (m : Model t)

def ringSpace : Submodule ℂ (End ℂ X) where
  carrier := {D | ∀ a x, D (m.T a x) = m.T a (D x)}
  zero_mem' := fun _ _ => (map_zero _).symm
  add_mem' p q a x := by rw [LinearMap.add_apply,p a x,q a x,LinearMap.add_apply,map_add]
  smul_mem' c _ p a x := by rw [LinearMap.smul_apply,p a x,LinearMap.smul_apply,map_smul]

def test : m.ringSpace →ₗ[ℂ] X := (LinearMap.applyₗ m.z).domRestrict _

theorem test_iso : Function.Bijective m.test := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro D h
    apply Subtype.ext
    apply LinearMap.ker_eq_top.mp
    apply m.generates h
    intro a x p
    rw [LinearMap.mem_ker,D.property,LinearMap.mem_ker.mp p,map_zero]
  apply LinearMap.range_eq_top.mp
  apply m.generates
  · exact ⟨⟨LinearMap.id,fun _ _ => rfl⟩,rfl⟩
  rintro a _ ⟨D,rfl⟩
  refine ⟨⟨(m.T a).comp D.val,?_⟩,rfl⟩
  intro b x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,D.property,m.comm]

def link : X →ₗ[ℂ] End ℂ X :=
  m.ringSpace.subtype.comp (LinearEquiv.ofBijective m.test m.test_iso).symm.toLinearMap

theorem pass (l : X) (a : V) (x : X) : m.link l (m.T a x) = m.T a (m.link l x) :=
  ((LinearEquiv.ofBijective m.test m.test_iso).symm l).property a x

theorem link_at (l : X) : m.link l m.z = l :=
  (LinearEquiv.ofBijective m.test m.test_iso).apply_symm_apply _

theorem link_start (x : X) : m.link m.z x = x := by
  have e : (⟨m.link m.z,m.pass _⟩ : m.ringSpace) = ⟨LinearMap.id,fun _ _ => rfl⟩ :=
    m.test_iso.injective (m.link_at m.z)
  exact LinearMap.congr_fun (congrArg Subtype.val e) x

theorem link_action (l : X) (a : V) (x : X) :
    m.link (m.T a l) x = m.T a (m.link l x) := by
  have e : (⟨m.link (m.T a l),m.pass _⟩ : m.ringSpace) =
      ⟨(m.T a).comp (m.link l),fun b w => by
        rw [LinearMap.comp_apply,LinearMap.comp_apply,m.pass,m.comm]⟩ := by
    apply m.test_iso.injective
    change m.link (m.T a l) m.z = m.T a (m.link l m.z)
    rw [m.link_at,m.link_at]
  exact LinearMap.congr_fun (congrArg Subtype.val e) x

def reduction : X →ₗ[ℂ] Datum 40 := (LinearMap.applyₗ r.y).comp m.p

theorem reduce_shift (a : V) (x : X) : m.reduction (m.T a x) = m.p x a := m.at_y a x

end Model

end Rank41.Nine

#print axioms Rank41.Nine.Model.test_iso
#print axioms Rank41.Nine.Model.link_start
#print axioms Rank41.Nine.Model.link_action
