import CohortPlaneFour

/-! # Sums of local coefficients and the two radial tests -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} 
open CoefficientRankSum RectangularCompletion
open scoped Classical


abbrev Combinations (r : Radial 40) := V →ₗ[ℂ] r.pairSpace

namespace FrameSum
variable (t : Twv.Frame r)

def atWord (a : V) : r.pairSpace →ₗ[ℂ] Words 40 :=
  (LinearMap.applyₗ a).comp ((LinearMap.fst ℂ (V →ₗ[ℂ] Words 40) Twv.Form).comp t.base)

def total : Combinations r →ₗ[ℂ] Words 40 :=
  ∑ i, (atWord t (Seven.axis i)).comp (LinearMap.applyₗ (Seven.axis i))

def projected := (Slc.project r.F r.i r.j).comp (total t)

theorem at_word (a : V) (u : r.pairSpace) (x : V)
    (p : OpenSlot r.F r.i r.j (vecMulVec x r.y)) :
    raw r.F (vecMulVec x r.y) (atWord t a u) = vecMulVec a (t.R (vecMulVec x r.y) u) := by
  change raw _ _ ((t.base u).1 a) = _
  rw [(t.base_legal u).2.2.2 _ p,t.base_decode,t.core_y,t.base_snd,t.corr_y,add_zero]

theorem test (C : Combinations r) (x a : V)
    (p : OpenSlot r.F r.i r.j (vecMulVec x r.y)) :
    vecMul a (raw r.F (vecMulVec x r.y) (total t C)) = t.R (vecMulVec x r.y) (C a) := by
  rw [total,LinearMap.sum_apply,map_sum,vecMul_sum]
  conv_rhs => rw [← coord_sum a,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.comp_apply,at_word _ _ _ _ p,vecMul_vecMulVec,map_smul,map_smul]
  simp [Seven.axis]

theorem kernel_pair {C : Combinations r} (h : C ∈ LinearMap.ker (projected t)) :
    ∃ w : V, ∀ a : V, t.R r.X (C a) = (a ⬝ᵥ r.x) • w ∧
      t.R r.P (C a) = (a ⬝ᵥ r.p) • w := by
  obtain ⟨B,b⟩ := (Submodule.Quotient.mk_eq_zero _).mp
    (show Slc.project r.F r.i r.j (total t C) = 0 from h)
  refine ⟨vecMul r.y B,fun a => ?_⟩
  have u (x) (p : OpenSlot r.F r.i r.j (vecMulVec x r.y)) :
      t.R (vecMulVec x r.y) (C a) = (a ⬝ᵥ x) • vecMul r.y B := by
    rw [← test t C x a p,← b,Twv.raw,LinearMap.comp_apply,Slc.diag_record p,
      recover _ r.correct,vecMulVec_mul,vecMul_vecMulVec]
  exact ⟨u r.x (Slc.X_open r),u r.p (Slc.P_open r)⟩

end FrameSum

end Rank41.Ten

#print axioms Rank41.Ten.FrameSum.kernel_pair
