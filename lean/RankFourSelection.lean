import SingleCluster

/-! # A pencil through a full-rank coefficient -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


theorem pair_corrections {A B C : Mat4} {a b c : ℂ} (r : B.rank = 4)
    (ha : (a • B - A).rank ≤ 1) (hb : (b • C - A).rank ≤ 1)
    (hc : (C - c • B).rank ≤ 1) : ((b • C - A) - (a • B - A)).rank ≤ 1 := by
  let D := (b • C - A) - (a • B - A)
  have d : D.rank ≤ 2 :=
    (matrix_rank_sub _ _).trans (Nat.add_le_add hb ha)
  have small := (matrix_rank_smul_le b _).trans hc
  have eq : b • (C - c • B) - D = (a - b*c) • B := by
    unfold D
    module
  by_cases t : a - b*c = 0
  · rw [t,zero_smul,sub_eq_zero] at eq
    rw [eq] at small
    exact small
  have lt := matrix_rank_sub (b • (C - c • B)) D
  rw [eq,matrix_rank_smul t,r] at lt
  omega

variable {ι : Type} [Fintype ι] (F : Square ℂ ι)

theorem rank_four_selects (h : Correct F) (size : Fintype.card ι ≤ 40)
    (i : ι) (hi : (first F i).rank = 4) : Selected F := by
  classical
  by_contra bad
  let S := Finset.univ.filter fun j => 1 < (first F j).rank
  have lo (j) (hj : j ∉ S) : (first F j).rank ≤ 1 := by simpa [S] using hj
  have full (j : ↥S) : (first F j).rank = 4 := by
    have t := (Finset.mem_filter.mp j.property).2
    obtain ⟨c,hc⟩ := not_selected F bad (i := i) (by omega) j
    have nc : c ≠ 0 := by
      rintro rfl
      simp at hc
      omega
    have b := matrix_rank_sub (first F j) (first F j - c • first F i)
    rw [sub_sub_cancel,matrix_rank_smul nc,hi] at b
    have v := matrix_rank_cap (first F j)
    have ne : (first F j).rank ≠ 3 := fun eq => bad (rank_three_selects F h size _ eq)
    omega
  have norm (j : ↥S) : ∃ a : ℂ, a ≠ 0 ∧ (a • first F j - first F i).rank ≤ 1 := by
    obtain ⟨c,hc⟩ := not_selected F bad (i := i) (by omega) j
    have nc : c ≠ 0 := by
      rintro rfl
      simp [full j] at hc
    refine ⟨c⁻¹,inv_ne_zero nc,?_⟩
    have b := (matrix_rank_smul_le c⁻¹ _).trans hc
    rwa [smul_sub,inv_smul_smul₀ nc] at b
  choose a nz small using norm
  let M : S → Mat4 := fun j => a j • first F j - first F i
  have dif (j k : S) : (M k - M j).rank ≤ 1 := by
    obtain ⟨c,hc⟩ := not_selected F bad (i := j.val) (by rw [full j]; decide) k
    exact pair_corrections (full j) (small j) (small k) hc
  rcases rank_one_clique M small dif with ⟨u,nu,col⟩ | ⟨u,nu,row⟩
  · apply no_cluster F S h size hi nu lo
    intro k hk
    let j : S := ⟨k,hk⟩
    obtain ⟨w,hw⟩ := col j
    refine ⟨(a j)⁻¹,(a j)⁻¹ • w,?_⟩
    have t : a j • first F k = first F i + vecMulVec u w := by
      rw [← hw,add_comm]
      exact (sub_add_cancel _ _).symm
    rw [vecMulVec_smul,← smul_add,← t,inv_smul_smul₀ (nz j)]
  · apply no_cluster (reflect F) S (reflect_correct F h) size
      (i := i) (by rw [reflect_rank,hi]) nu (fun k hk => by rw [reflect_rank]; exact lo k hk)
    intro k hk
    let j : S := ⟨k,hk⟩
    obtain ⟨w,hw⟩ := row j
    refine ⟨(a j)⁻¹,(a j)⁻¹ • w,?_⟩
    have t : a j • (first F k).transpose = (first F i).transpose + vecMulVec u w := by
      rw [← hw,add_comm]
      dsimp only [M,j]
      rw [Matrix.transpose_sub,Matrix.transpose_smul,sub_add_cancel]
    rw [reflect_first,reflect_first,vecMulVec_smul,← smul_add,← t,inv_smul_smul₀ (nz j)]

end Rank41

#print axioms Rank41.rank_four_selects
