import TriangularRank
import OperatorFlatten
import FamilyRank

/-! # Rank-three reference matrices and rank-one differences -/

noncomputable section
namespace Rank41.Triangular
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] (F : Square ℂ ι)

def part (i : ι) (R : Mat4) : Cube →ₗ[ℂ] V →ₗ[ℂ] ℂ where
  toFun X :=
    { toFun := fun u => signal F i (R.transpose *ᵥ u) X
      map_add' := fun a b => by
        simp only [signal,LinearMap.comp_apply,mulVec_add,swap_add,map_add]
      map_smul' := fun c a => by
        simp only [signal,LinearMap.comp_apply,mulVec_smul,swap_smul,map_smul,
          RingHom.id_apply] }
  map_add' X Y := by
    apply LinearMap.ext
    intro u
    exact map_add (signal F i (R.transpose *ᵥ u)) X Y
  map_smul' c X := by
    apply LinearMap.ext
    intro u
    exact map_smul (signal F i (R.transpose *ᵥ u)) c X

omit [Fintype ι] in
theorem part_rank (i : ι) (R : Mat4) : rk (part F i R) ≤ R.rank := by
  let K := LinearMap.ker R.transpose.mulVecLin
  have z : ∀ X, K ≤ LinearMap.ker (part F i R X) := by
    intro X u hu
    change pairing (F.output i) (swap (R.transpose *ᵥ u) X) = 0
    rw [show R.transpose *ᵥ u = 0 from hu,swap_zero,map_zero]
  have a := rk_vanish (part F i R) K z
  rw [finrank_self,mul_one] at a
  have b := R.transpose.mulVecLin.finrank_range_add_finrank_ker
  change R.transpose.rank + finrank ℂ K = finrank ℂ V at b
  rw [Matrix.rank_transpose] at b
  rw [← b,Nat.add_sub_cancel] at a
  exact a

def base (s : ι → ℂ) : Mat4 →ₗ[ℂ] Mat4 :=
  ∑ i, (s i • pairing (F.output i)).smulRight (second F i)

theorem base_rank (s : ι → ℂ) (S : Finset ι) (hs : ∀ i ∉ S, s i = 0) :
    rk (base F s) ≤ S.card := by
  classical
  refine (rk_total _).trans ?_
  have eq : S.card = ∑ i : ι, if i ∈ S then 1 else 0 := by simp
  rw [eq]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    exact rk_single _ _
  · rw [if_neg hi,hs i hi,zero_smul]
    apply Nat.le_zero.mpr
    apply Submodule.finrank_eq_zero.mpr
    apply LinearMap.range_eq_bot.mpr
    ext x a b
    simp

def constraints (A : Mat4) (s : ι → ℂ) :=
  collect fun i => part F i (first F i - s i • A)

theorem fixed_base (h : Correct F) (A : Mat4) (s : ι → ℂ) :
    Fixed (A := ↥(LinearMap.ker (constraints F A s))) A.transpose.mulVecLin (base F s) (LinearMap.ker (constraints F A s)).subtype := by
  intro X u
  change X.val u = base F s (swap (A.transpose *ᵥ u) X.val)
  rw [flatten F h,base,LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  let f := part F i (first F i - s i • A)
  have q : f X.val = 0 := congrArg (fun t : LinearMap.range f => t.val)
    (congrFun (show constraints F A s X.val = 0 from X.property) i)
  have w : pairing (F.output i) (swap ((first F i - s i • A).transpose *ᵥ u) X.val) = 0 :=
    LinearMap.congr_fun q u
  rw [Matrix.transpose_sub,Matrix.transpose_smul,sub_mulVec,smul_mulVec,
    sub_eq_add_neg,← neg_one_smul ℂ (s i • _),swap_add,swap_smul,swap_smul,
    map_add,map_smul,map_smul,neg_one_smul,← sub_eq_add_neg,sub_eq_zero] at w
  rw [signal,LinearMap.comp_apply,w,LinearMap.smulRight_apply,LinearMap.smul_apply]

theorem reference_bound (h : Correct F) {A : Mat4} (ha : A.rank = 3) (s : ι → ℂ) :
    40 ≤ ∑ i, (first F i - s i • A).rank ∧
    52 ≤ rk (base F s) + ∑ i, (first F i - s i • A).rank := by
  have c := three_limit (A := ↥(LinearMap.ker (constraints F A s))) _ _ _ (fixed_base F h A s) (Submodule.subtype_injective _) (by
    change A.transpose.rank = 3
    rwa [Matrix.rank_transpose])
  have a := (constraints F A s).finrank_range_add_finrank_ker
  rw [dim_cube] at a
  have b : rk (constraints F A s) ≤ ∑ i, (first F i - s i • A).rank :=
    (rk_collect _).trans (Finset.sum_le_sum (fun i _ => part_rank F i _))
  unfold rk at b
  omega

end Rank41.Triangular

#print axioms Rank41.Triangular.reference_bound
