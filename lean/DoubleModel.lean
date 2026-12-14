import DoubleFaithful

/-! # Two commuting actions in fixed coordinates -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


abbrev X := Fin 12 → ℂ

theorem dimX : finrank ℂ X = 12 := by simp [X]

namespace Chart
variable (d : Chart t)

theorem second_exact :
    d.secondMatch.map (both (Datum 40) r.y) = d.firstMatch :=
  (match_exact d.third_exact.1.ge d.first_dim.le d.kernel_two).2.2

end Chart

/-- The two actions, their compatible projections, and the central vector. -/
structure Model (d : Chart t) where
  A : V →ₗ[ℂ] End ℂ X
  B : V →ₗ[ℂ] End ℂ X
  unitA : ∀ x, A r.y x = x
  unitB : ∀ x, B r.y x = x
  commA : ∀ a b x, A a (A b x) = A b (A a x)
  commB : ∀ a b x, B a (B b x) = B b (B a x)
  p : X →ₗ[ℂ] Tensor 40
  sur : LinearMap.range p = t.pool
  sep : ∀ x, (∀ a, p (A a x) = 0) → x = 0
  swap : ∀ a b x, p (A a x) b = p (A b x) a
  left : End ℂ X
  right : End ℂ X
  passL : ∀ a x, left (B a x) = A a (left x)
  passR : ∀ a x, right (B a x) = A a (right x)
  matched : LinearMap.range ((p.comp left).prod (p.comp right)) = d.secondMatch
  z : X
  zeroL : p (left z) = 0
  zeroR : p (right z) = 0
  free : Function.Injective (B.flip z)

def coordinates12 {U : Type} [AddCommMonoid U] [Module ℂ U] (k : finrank ℂ U = 12) :
    X ≃ₗ[ℂ] U := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := U)
  have := Module.finite_of_finrank_pos (show 0 < finrank ℂ U by rw [k];decide)
  exact LinearEquiv.ofFinrankEq _ _ (dimX.trans k.symm)

def change {U : Type} [AddCommMonoid U] [Module ℂ U] (e : X ≃ₗ[ℂ] U)
    (T : V →ₗ[ℂ] End ℂ U) : V →ₗ[ℂ] End ℂ X where
  toFun a := e.symm.toLinearMap.comp ((T a).comp e.toLinearMap)
  map_add' a b := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply,map_add,LinearMap.add_apply]
  map_smul' c a := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply]

theorem change_eval {U : Type} [AddCommMonoid U] [Module ℂ U] (e : X ≃ₗ[ℂ] U)
    (T : V →ₗ[ℂ] End ℂ U) (a : V) (x : X) :
    e (change e T a x) = T a (e x) := e.apply_symm_apply _

end Rank41.Ten

#print axioms Rank41.Ten.Chart.second_exact
#print axioms Rank41.Ten.change_eval
