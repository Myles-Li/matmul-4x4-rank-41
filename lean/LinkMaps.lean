import LinkGraph

/-! # Linear dependence of the compatible map on the functional -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t} (m : Model d)


namespace Model

theorem existence (l : DualX) : ∃ K, m.Fits l K := by
  let D : Submodule ℂ DualX :=
    { carrier := {a | ∃ K, m.Fits a K}
      zero_mem' := ⟨0, by simpa using m.fit_left.smul 0⟩
      add_mem' := by
        rintro _ _ ⟨K,h⟩ ⟨J,g⟩
        exact ⟨_,h.add g⟩
      smul_mem' := by
        rintro c _ ⟨K,h⟩
        exact ⟨_,h.smul c⟩ }
  have h : D = ⊤ := by
    apply m.generate D ⟨_,m.fit_left⟩ ⟨_,m.fit_right⟩
    rintro c _ ⟨K,u⟩
    exact ⟨_,u.shifted c⟩
  change l ∈ D
  rw [h]
  trivial

def link : DualX →ₗ[ℂ] End ℂ X where
  toFun l := (m.existence l).choose
  map_add' a b := ((m.existence _).choose_spec).unique
    ((m.existence a).choose_spec.add (m.existence b).choose_spec)
  map_smul' c a := ((m.existence _).choose_spec).unique
    ((m.existence a).choose_spec.smul c)

theorem fits (l : DualX) : m.Fits l (m.link l) := (m.existence l).choose_spec

theorem link_shift (l : DualX) (a : V) :
    m.link (l.comp (m.A a)) = (m.link l).comp (m.B a) :=
  (m.fits _).unique ((m.fits l).shifted a)

theorem link_action (l : DualX) (a : V) (x : X) :
    m.link (l.comp (m.A a)) x = m.A a (m.link l x) := by
  rw [m.link_shift,LinearMap.comp_apply,(m.fits l).pass]

theorem link_f : m.link (m.theta d.f) = m.right := (m.fits _).unique m.fit_left

theorem link_j : m.link (m.theta d.j) = -m.left := (m.fits _).unique m.fit_right

end Model

end Rank41.Ten

#print axioms Rank41.Ten.Model.link_action
#print axioms Rank41.Ten.Model.link_f
#print axioms Rank41.Ten.Model.link_j
