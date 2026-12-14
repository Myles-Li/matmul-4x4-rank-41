import RankThreeBase

/-! # Selecting a pencil through a rank-three coefficient -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


/-- A pencil with no nonzero rank-one member and a member of rank at least three. -/
structure Eligible (A B : Mat4) : Prop where
  first : 2 ≤ A.rank
  diff : ∀ c : ℂ, 2 ≤ (B - c • A).rank
  high : 3 ≤ A.rank ∨ 3 ≤ (A+B).rank

variable {ι : Type} [Fintype ι] (F : Square ℂ ι)

def Selected := ∃ i j, Eligible (first F i) (first F j)

omit [Fintype ι] in
theorem not_selected (bad : ¬ Selected F) {i : ι} (hi : 3 ≤ (first F i).rank) (j : ι) :
    ∃ c : ℂ, (first F j - c • first F i).rank ≤ 1 := by
  by_contra! no
  exact bad ⟨i,j,⟨by omega,fun c => by have d := no c; omega,Or.inl hi⟩⟩

theorem rank_three_selects (h : Correct F) (size : Fintype.card ι ≤ 40)
    (i : ι) (hi : (first F i).rank = 3) : Selected F := by
  classical
  by_contra bad
  choose c hc using not_selected F bad hi.ge
  let t := fun j => if j = i then (1 : ℂ) else c j
  have a := (Triangular.reference_bound F h hi t).1
  have b : ∑ j, (first F j - t j • first F i).rank ≤
      ∑ j : ι, if j = i then (0 : ℕ) else 1 := by
    apply Finset.sum_le_sum
    intro j _
    by_cases e : j = i
    · subst j; simp [t]
    · simpa only [t,if_neg e] using hc j
  have bound := a.trans b
  have eq : (Finset.univ.filter fun j : ι => ¬ j = i) = Finset.univ.erase i := by
    ext k; simp
  simp [Finset.sum_ite,eq,Finset.card_erase_of_mem] at bound
  omega

theorem many_corrections (h : Correct F) (size : Fintype.card ι ≤ 40) {A : Mat4}
    (ha : A.rank = 3) (S : Finset ι) (hs : ∀ i ∉ S, (first F i).rank ≤ 1)
    (small : ∀ i ∈ S, ∃ c : ℂ, (first F i - c • A).rank ≤ 1) :
    12 ≤ S.card := by
  classical
  have p (i : ι) : ∃ c : ℂ, (first F i - c • A).rank ≤ 1 ∧ (i ∉ S → c = 0) := by
    by_cases e : i ∈ S
    · obtain ⟨c,cc⟩ := small i e
      exact ⟨c,cc,fun h => False.elim (h e)⟩
    · exact ⟨0,by simpa using hs i e,fun _ => rfl⟩
  choose c d g using p
  have a := (Triangular.reference_bound F h ha c).2
  have b := Triangular.base_rank F c S g
  have t := Finset.sum_le_sum (s := Finset.univ) fun i _ => d i
  rw [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ] at t
  omega

end Rank41

#print axioms Rank41.rank_three_selects
#print axioms Rank41.many_corrections
