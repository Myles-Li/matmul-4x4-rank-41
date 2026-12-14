import QuintHigh

/-! # A common left kernel for high-rank members would contradict full column support -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv

namespace Five
variable {h k : V} (a : Five r s h k)
include a


theorem null_line (p : ¬ Fixed r h k) (b c : ℂ) (l : 3 ≤ (combo r b c).rank) :
    ∃ z : V, z ≠ 0 ∧ (combo r b c).transpose *ᵥ z = 0 ∧
      ∀ i, a.u i ⬝ᵥ z ≠ 0 → Root r h k (a.t i) := by
  obtain ⟨j,_,n⟩ := a.two_ordinary p 0
  obtain ⟨z,v,e,_⟩ := a.restrict_rank p b c n
  refine ⟨z,v,e,fun i m => by_contra fun k => ?_⟩
  obtain ⟨y,t,x,w⟩ := a.restrict_rank p b c k
  let T := LinearMap.ker (combo r b c).transpose.mulVecLin
  have d := ker_dim (combo r b c).transpose
  rw [Matrix.rank_transpose] at d
  have count : (combo r b c).rank + finrank ℂ T = 4 := d
  have bound : finrank ℂ T ≤ 1 := by omega
  have s := Submodule.eq_of_le_of_finrank_le (show ray y ≤ T from
    (Submodule.span_singleton_le_iff_mem _ _).mpr x)
    (by rw [show finrank ℂ (ray y) = 1 from finrank_span_singleton t];exact bound)
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp (s.ge (show z ∈ T from e))
  exact m (by rw [dotProduct_smul,w,smul_zero])

theorem common (p : ¬Fixed r h k) :
    ∃ z : V, z ≠ 0 ∧ ∀ b c, 3 ≤ (combo r b c).rank → (combo r b c).transpose *ᵥ z = 0 := by
  obtain ⟨g,l,e⟩ : ∃ g l, 3 ≤ (combo r g l).rank := by
    rcases a.chosen.eligible.high with m|m
    · exact ⟨1,0,by simpa [combo] using m⟩
    exact ⟨1,1,by simpa [combo] using m⟩
  obtain ⟨z,n,_,u⟩ := a.null_line p g l e
  obtain ⟨i,m⟩ := a.active n
  refine ⟨z,n,fun b c h => ?_⟩
  obtain ⟨w,d,j,k⟩ := a.null_line p b c h
  have v (l) (t : a.u l ⬝ᵥ w ≠ 0) : l = i :=
    a.distinct (a.unique_root p (k l t) (u i m))
  obtain ⟨l,q⟩ := a.active d
  have eq := v l q
  subst l
  let r₀ := (a.u i ⬝ᵥ z) / (a.u i ⬝ᵥ w)
  have t : z = r₀ • w := by
    apply sub_eq_zero.mp
    apply a.separates
    intro o
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
    by_cases l : o = i
    · subst o
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ q).symm
    have f : a.u o ⬝ᵥ z = 0 := by_contra fun t =>
      l (a.distinct (a.unique_root p (u o t) (u i m)))
    have y : a.u o ⬝ᵥ w = 0 := by_contra fun t => l (v o t)
    rw [f,y,mul_zero,sub_zero]
  rw [t,mulVec_smul,j,smul_zero]

end Five

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Five.null_line
#print axioms Rank41.Radial.Quint.Five.common
