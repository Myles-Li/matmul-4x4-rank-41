import QuintConstant

/-! # The image plane is fixed -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv

namespace Five
variable {h k : V} (a : Five r s h k)
include a


theorem high : ∃ b c, 3 ≤ (combo r b c).rank := by
  rcases a.chosen.eligible.high with m|m
  · exact ⟨1,0,by simpa [combo] using m⟩
  exact ⟨1,1,by simpa [combo] using m⟩

theorem fixed : Fixed r h k := by
  by_contra p
  obtain ⟨z,n,q⟩ := a.common p
  obtain ⟨b,c,w⟩ := a.high
  have all (d e : ℂ) : (combo r d e).transpose *ᵥ z = 0 := by
    obtain ⟨t,l⟩ := (Motion.keep_rank (combo r b c).mulVecLin (combo r d e).mulVecLin).exists
    have j : combo r (d - t*b) (e - t*c) = combo r d e - t • combo r b c := by
      simp only [combo,sub_smul,mul_smul,smul_add]
      abel
    have k : (combo r d e).mulVecLin - t • (combo r b c).mulVecLin =
        (combo r (d-t*b) (e-t*c)).mulVecLin := by
      rw [j]
      apply LinearMap.ext
      intro x
      rw [LinearMap.sub_apply,LinearMap.smul_apply,mulVecLin_apply,mulVecLin_apply,
        mulVecLin_apply,sub_mulVec,smul_mulVec]
    rw [k] at l
    have f := q _ _ (w.trans l)
    rwa [j,transpose_sub,transpose_smul,sub_mulVec,smul_mulVec,q b c w,smul_zero,sub_zero] at f
  have x : (entries r.A).transpose *ᵥ z = 0 := by simpa [combo] using all 1 0
  have y : (entries r.N).transpose *ᵥ z = 0 := by simpa [combo] using all 0 1
  apply n
  apply r.broad_null a.broad
  intro u
  rw [read_outer',read_outer',x,y,zero_dotProduct]
  exact ⟨rfl,rfl⟩

end Five

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Five.fixed
