import SlopeSpanning

/-! # The loss of one of the two anchor conditions -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


open CoefficientRankSum RectangularCompletion

variable {D : Submodule ℂ V}

theorem vanishing_size (h : Plane.Two D) : finrank ℂ (vanishOn D) ≤ 8 := by
  have k : vanishOn D ≤ rowsIn (ann D) := by
    intro M p v
    apply ann_iff.mpr
    intro x a
    rw [← dotProduct_mulVec,vanishOn_iff.mp p _ a,dotProduct_zero]
  have e := ann_dim D
  apply (Submodule.finrank_mono k).trans
  apply (row_ceiling _).trans
  rw [show finrank ℂ (ann D) = 2 by rw [show finrank ℂ D = 2 from h] at e;omega]

theorem read_vanish {A : LabelRead} (v : ∀ M ∈ vanishOn D, A M = 0) :
    ann D ≤ LinearMap.ker (entries A).mulVecLin := by
  intro y h
  change entries A *ᵥ y = 0
  apply dot_tests
  intro x
  rw [← read_outer]
  apply v
  exact vanishOn_iff.mpr (fun z k => by rw [outer_apply,ann_iff.mp h z k,zero_smul])

theorem two_readings {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (S : Submodule ℂ X) (A N : X →ₗ[ℂ] ℂ)
    (h : finrank ℂ (S.map (A.prod N)) ≤ 1) (k : ¬ ∀ M ∈ S, A M = 0) :
    ∃ c : ℂ, ∀ M ∈ S, (N - c • A) M = 0 := by
  push Not at k
  obtain ⟨M,a,b⟩ := k
  have v : (A M,N M) ∈ S.map (A.prod N) := ⟨_,a,rfl⟩
  have n : (A M,N M) ≠ (0 : Two) := fun e => b (congrArg Prod.fst e)
  refine ⟨N M / A M,fun W p => ?_⟩
  have e := Seven.line_comparison h v n (Submodule.mem_span_singleton_self _)
    (show (A W,N W) ∈ S.map (A.prod N) from ⟨_,p,rfl⟩)
  obtain ⟨c,t⟩ := Submodule.mem_span_singleton.mp e
  have f : c * A M = A W := congrArg Prod.fst t
  have g : c * N M = N W := congrArg Prod.snd t
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,← f,← g,mul_left_comm,
    div_mul_cancel₀ _ b,sub_self]

end Rank41.Ten

#print axioms Rank41.Ten.vanishing_size
#print axioms Rank41.Ten.read_vanish
#print axioms Rank41.Ten.two_readings
