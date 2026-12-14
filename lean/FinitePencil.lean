import MatrixSupports

/-! # Exceptional directions of a matrix pencil -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


/-- Compress to the range of A. Every rank drop yields an eigenvalue there. -/
theorem finite_drop (A N : Mat4) : Set.Finite {c : ℂ | (N - c • A).rank < A.rank} := by
  obtain ⟨s,hs⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨p,hp⟩ := (cols A).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  let H : End ℂ (cols A) := p.comp (N.mulVecLin.comp s)
  refine H.finite_hasEigenvalue.subset ?_
  intro c hc
  let T := (N - c • A).mulVecLin
  have ne : LinearMap.ker (T.rangeRestrict.comp s) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt hc
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  apply End.hasEigenvalue_of_hasEigenvector (x := v)
  refine ⟨End.mem_eigenspace_iff.mpr ?_,nv⟩
  have eq : (N - c • A) *ᵥ (s v) = 0 :=
    congrArg Subtype.val (show T.rangeRestrict (s v) = 0 from hv)
  have h : A *ᵥ (s v) = v.val := congrArg Subtype.val (LinearMap.congr_fun hs v)
  rw [sub_mulVec,smul_mulVec,h,sub_eq_zero] at eq
  change p (N *ᵥ (s v)) = _
  rw [eq,map_smul,show p v.val = v from LinearMap.congr_fun hp v]

theorem finite_low {A : Mat4} (r : 3 ≤ A.rank) (N : Mat4) :
    Set.Finite {c : ℂ | (N - c • A).rank ≤ 2} :=
  (finite_drop A N).subset fun c h => show (N - c • A).rank < A.rank from
    Nat.lt_of_le_of_lt h r

theorem another_high {A : Mat4} (r : 3 ≤ A.rank) (N : Mat4) :
    ∃ c : ℂ, 3 ≤ (N - c • A).rank := by
  obtain ⟨c,hc⟩ := (finite_low r N).exists_notMem
  exact ⟨c,Nat.lt_of_not_ge hc⟩

end Rank41.Pencil

#print axioms Rank41.Pencil.finite_drop
#print axioms Rank41.Pencil.another_high
