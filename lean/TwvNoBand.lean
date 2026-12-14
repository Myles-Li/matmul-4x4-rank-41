import TwvAtlasBound

/-! # A two-dimensional stable kernel is impossible at length forty -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem two_equiv {X : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    (d : finrank ℂ X = 2) : Nonempty (Two ≃ₗ[ℂ] X) := by
  let : AddCommGroup X := Module.addCommMonoidToAddCommGroup ℂ
  exact ⟨LinearEquiv.ofFinrankEq _ _ (dim_two.trans d.symm)⟩

namespace Frame
variable (t : Frame r)

theorem no_band (size : n ≤ 40) (two : r.I.card = 2) (s : ¬ r.HasPair)
    (e : Eligible (entries r.A) (entries r.N)) (w : Wide r.F r.y) (st : t.Stable)
    (d : finrank ℂ (LinearMap.ker t.res) = 2) : False := by
  let K := LinearMap.ker t.res
  obtain ⟨z⟩ := two_equiv (X := K) d
  let J := K.subtype.comp z.toLinearMap
  have eq : LinearMap.range J = K := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact (z x).property
    intro x hx
    exact ⟨z.symm ⟨x,hx⟩,congrArg Subtype.val (z.apply_symm_apply _)⟩
  let b : Band r := {
    toFrame := t
    two := two
    no := s
    wide := w
    J := J
    inj := K.subtype_injective.comp z.injective
    stable := st
    eq := eq }
  obtain ⟨B,hB⟩ := b.lift_all
  let a : Atlas r := {
    toBand := b
    P := LinearEquiv.ofFinrankEq _ _ (by rw [dimV,finrank_prod,dim_two])
    B := B
    link := hB }
  have h := a.bound e
  omega

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.no_band
