import TwvKernel

/-! # Exclusion of the two-row case -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} (r : Radial n)


theorem four_equiv {X : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    (d : finrank ℂ X = 4) : Nonempty (V ≃ₗ[ℂ] X) := by
  let : AddCommGroup X := Module.addCommMonoidToAddCommGroup ℂ
  exact ⟨LinearEquiv.ofFinrankEq _ _ (dimV.trans d.symm)⟩

theorem no_two (size : n ≤ 40) (g : r.Covered) (s : ¬ r.HasPair)
    (p : Eligible (entries r.A) (entries r.N)) (h : finrank ℂ r.simult = 12)
    (f : finrank ℂ r.pairSpace = 2) (e : finrank ℂ r.E = 2) : False := by
  obtain ⟨t,_⟩ := normalize_two g h s f e Motion.general_all
  have a := r.quotient_dim
  have i := r.size
  have q : finrank ℂ r.Q = 0 := by omega
  have z : t.ZeroCorrection := t.all_flat s f
  obtain ⟨p'⟩ := four_equiv (t.dim_sys z q f)
  let b : Basis r := {
    toFrame := t
    zeroCorrection := z
    no := s
    u := LinearEquiv.ofFinrankEq _ _ (by rw [f]; simp [Two,finrank_prod])
    p := p' }
  have bnd := b.bound p
  omega

end Rank41.Twv

#print axioms Rank41.Twv.no_two
