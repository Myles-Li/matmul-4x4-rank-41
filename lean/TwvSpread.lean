import TwvChain

/-! # Two successive lifts in the simultaneous system -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem Peak.spread {X : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    {S : Submodule ℂ (V →ₗ[ℂ] X)} {y : V} (m : Peak S y)
    {T : V →ₗ[ℂ] X} (h : T ∈ S) (z : T y = 0) (b : V) :
    ∃ U ∈ S, U y = T b ∧ ∃ L ∈ S, L y = U b := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  exact Peak.lift_twice (X := X) m h z b

theorem Wide.lifts {F : Square ℂ (Fin n)} {i j : Fin n} {y : V} (m : Wide F y)
    {T : Tensor n} (h : Compatible F i j T) (z : T y = 0) (b : V) :
    ∃ U, Compatible F i j U ∧ U y = T b ∧
      ∃ L, Compatible F i j L ∧ L y = U b :=
  (m i j).spread (T := T) h z b

end Rank41.Twv

#print axioms Rank41.Twv.Wide.lifts
