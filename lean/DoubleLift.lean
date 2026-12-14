import DoubleTrace

/-! # Matched polynomial data yield matched tensor pairs -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


variable {X : Type} [AddCommMonoid X] [Module ℂ X] {n : ℕ}

structure Matching (e : Equations) (n : ℕ) (S : Submodule ℂ (V →ₗ[ℂ] X))
    (D : FormsDual (n+1) →ₗ[ℂ] X) (P : Submodule ℂ (Twins X)) : Prop
    extends Encoding e n S D where
  into_pair : ∀ f ∈ e.solutions n, ∀ g ∈ e.solutions n, Agree f g →
    (extend D f,extend D g) ∈ P

namespace Matching
variable {e : Equations} {S : Submodule ℂ (V →ₗ[ℂ] X)} {D : FormsDual (n+1) →ₗ[ℂ] X}
    {P : Submodule ℂ (Twins X)}

theorem lift (h : Matching e n S D P) :
    Matching e (n+1) (prolong S) (extend D) (matchIn (prolong S) P) where
  toEncoding := h.toEncoding.step
  into_pair _ m _ j k := match_iff.mpr
    ⟨⟨h.toEncoding.step.into _ m,h.toEncoding.step.into _ j⟩,fun a =>
      h.into_pair _ (e.down_solution m a) _ (e.down_solution j a) (k.downward a)⟩

theorem lower [Module.Finite ℂ X] {D : FormsDual 4 →ₗ[ℂ] X}
    (h : Matching e 3 S D P) : 12 ≤ finrank ℂ P := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  let Q := ((extend D).comp partLeft).prod ((extend D).comp partRight)
  let L : e.pairedSolutions →ₗ[ℂ] P :=
    (Q.domRestrict e.pairedSolutions).codRestrict P fun x =>
      h.into_pair _ (parts_solution x.property).1 _ (parts_solution x.property).2
        (part_agree x.val)
  have i : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u k
    have l : Q u.val = (0,0) := congrArg Subtype.val k
    exact Subtype.ext (parts_zero
      (h.faith _ (parts_solution u.property).1 (congrArg Prod.fst l))
      (h.faith _ (parts_solution u.property).2 (congrArg Prod.snd l)))
  exact e.matched_twelve.trans (LinearMap.finrank_le_finrank_of_injective i)

end Matching

namespace Chart
variable (d : Chart t)

theorem restore_row {w : FormsDual 1} (m : w ∈ d.rows) :
    d.decode w ∈ t.sliceSpace ∧ d.code (d.decode w) = w := by
  obtain ⟨x,h,rfl⟩ := m
  rw [d.decode_at h]
  exact ⟨h,rfl⟩

theorem paired_row {f g : FormsDual 1} (m : f ∈ d.rows) (n : g ∈ d.rows) (k : Agree f g) :
    (d.decode f,d.decode g) ∈ d.firstMatch := by
  obtain ⟨u,a⟩ := d.restore_row m
  obtain ⟨v,b⟩ := d.restore_row n
  refine ⟨⟨u,v⟩,?_⟩
  change signal 40 d.f (d.decode f) + signal 40 d.j (d.decode g) = 0
  have r : vector e₀ f = signal 40 d.f (d.decode f) :=
    congrArg Prod.fst ((congrArg vectors a.symm).trans (d.coordinates _))
  have l : vector e₁ g = signal 40 d.j (d.decode g) :=
    congrArg Prod.snd ((congrArg vectors b.symm).trans (d.coordinates _))
  apply dot_tests
  intro x
  have j := k (lineForms (x,0)) (lineForms (0,x)) rfl (map_zero letter) (map_zero letter)
  simpa only [pair_at,zero_dotProduct,add_zero,zero_add,r,l,dotProduct_add] using j

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Matching.lower
#print axioms Rank41.Ten.Chart.paired_row
