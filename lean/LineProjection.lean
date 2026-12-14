import SupportCaps

/-! # Counting rank-two coefficients away from a line -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


theorem projected_drop (A : Mat4) {u : V} (nu : u ≠ 0) (hu : u ∈ rowSpace A)
    (L : Mat ℂ 3 4) (z : L *ᵥ u = 0) : (A * L.transpose).rank + 1 ≤ A.rank := by
  let f := L.mulVecLin.domRestrict (rowSpace A)
  have eq : LinearMap.range f = LinearMap.range (L * A.transpose).mulVecLin := by
    ext x
    constructor
    · rintro ⟨⟨w,⟨y,rfl⟩⟩,rfl⟩
      exact ⟨y,(mulVec_mulVec y L A.transpose).symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨⟨A.transpose *ᵥ y,cols_mem _ _⟩,mulVec_mulVec y L A.transpose⟩
  have ne : 0 < finrank ℂ (LinearMap.ker f) := by
    apply Nat.pos_of_ne_zero
    intro h
    have a := Submodule.finrank_eq_zero.mp h
    have v : (⟨u,hu⟩ : rowSpace A) ∈ LinearMap.ker f := z
    rw [a,Submodule.mem_bot] at v
    exact nu (congrArg Subtype.val v)
  have d := f.finrank_range_add_finrank_ker
  rw [eq,dimRows] at d
  change (L * A.transpose).rank + _ = _ at d
  rw [← Matrix.rank_transpose (A * L.transpose),Matrix.transpose_mul,Matrix.transpose_transpose]
  omega

variable {ι : Type} [Fintype ι] (F : Square ℂ ι)

open scoped Classical in
def highSet : Finset ι := Finset.univ.filter fun i => 1 < (first F i).rank

@[simp] theorem in_high (i : ι) : i ∈ highSet F ↔ 1 < (first F i).rank := by
  simp [highSet]

theorem rank_two_count (h : Correct F) (size : Fintype.card ι ≤ 40)
    (low : ∀ i, (first F i).rank ≤ 2) : 24 ≤ (highSet F).card := by
  classical
  have a := (all_rank_sums F h).1
  have b : ∑ i, (first F i).rank ≤ ∑ i : ι, (1 + if i ∈ highSet F then 1 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases e : i ∈ highSet F
    · rw [if_pos e]
      exact low i
    · rw [if_neg e]
      exact le_of_not_gt (fun u => e ((in_high _ _).mpr u))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
    Finset.sum_ite,Finset.filter_mem_eq_inter,Finset.univ_inter] at b
  omega

theorem away_count (h : Correct F) (size : Fintype.card ι ≤ 40)
    (low : ∀ i, (first F i).rank ≤ 2) (s : Finset ι)
    {u : V} (nu : u ≠ 0) (hs : ∀ i ∈ highSet F, i ∉ s → u ∈ rowSpace (first F i)) :
    8 ≤ s.card := by
  classical
  obtain ⟨L,J,id,z⟩ := matrix_kernel_section (Submodule.span ℂ {u}) (k := 3)
    (by rw [finrank_span_singleton nu])
  have lu := z u (Submodule.subset_span (Set.mem_singleton _))
  let G := sectionFormula F L J id
  have a := (all_rank_sums G (section_correct F h L J id)).1
  have b : ∑ i, (first G i).rank ≤ ∑ i : ι, (1 + if i ∈ s then 1 else 0) := by
    apply Finset.sum_le_sum
    intro i _
    rw [restricted_first]
    have t := Matrix.rank_mul_le_left (first F i) L.transpose
    by_cases e : i ∈ s
    · rw [if_pos e]
      exact t.trans (low i)
    rw [if_neg e]
    by_cases f : i ∈ highSet F
    · have v := projected_drop (first F i) nu (hs i f e) L lu
      have q := low i
      omega
    · exact t.trans (le_of_not_gt (fun k => f ((in_high _ _).mpr k)))
  simp [Finset.sum_add_distrib] at b
  omega

end Rank41

#print axioms Rank41.away_count
#print axioms Rank41.rank_two_count
