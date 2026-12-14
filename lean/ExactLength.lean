import LowerBoundScalarExtension

/-!
## Removing and splitting summands
Section 1 and the final step of Section 12. The same left and right reads
may occur at more than one index. The split is made at a specified index.
-/

namespace Rank41

open RectangularCompletion
open OMA.S_aist_rank_4x4_matrix_multiplication_char0

abbrev Square (K : Type*) [Field K] (ι : Type*) := Formula K 4 4 4 ι
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {n : ℕ}

def Correct (F : Square K ι) : Prop := ∀ A B, F.eval A B = A * B
def Live (F : Square K ι) (i : ι) : Prop :=
  F.left i ≠ 0 ∧ F.right i ≠ 0 ∧ F.output i ≠ 0
def Reduced (F : Square K ι) : Prop := ∀ i, Live F i

theorem correct_reindex {F : Square K ι} (h : Correct F) {κ : Type*} [Fintype κ]
    (e : κ ≃ ι) : Correct (F.reindex e) := by
  intro A B
  rw [Formula.eval_reindex, h]

theorem positive_length (F : Square K (Fin n)) (h : Correct F) : 0 < n := by
  cases n with
  | succ => exact Nat.succ_pos _
  | zero =>
    have t := h 1 1
    simp [Formula.eval] at t

theorem discard (F : Square K ι) (h : Correct F) :
    ∃ (t : ℕ) (G : Square K (Fin t)), t ≤ Fintype.card ι ∧ Correct G ∧ Reduced G := by
  classical
  let G : Square K {i // Live F i} :=
    ⟨fun i => F.left i, fun i => F.right i, fun i => F.output i⟩
  have g : Correct G := by
    intro A B
    let f (i : ι) := (F.left i A * F.right i B) • F.output i
    have dead : ∀ i : {i // ¬ Live F i}, f i.val = 0 := by
      intro i
      have hi := i.property
      simp only [Live, not_and, not_not] at hi
      by_cases l : F.left i.val = 0
      · simp [f,l]
      by_cases r : F.right i.val = 0
      · simp [f,r]
      simp [f,hi l r]
    have hh := Fintype.sum_subtype_add_sum_subtype (Live F) f
    rw [Finset.sum_eq_zero (fun i _ => dead i), add_zero] at hh
    exact hh.trans (h A B)
  let e := (Fintype.equivFin {i // Live F i}).symm
  exact ⟨_, G.reindex e, Fintype.card_subtype_le _, correct_reindex g e, fun i => (e i).property⟩

def splitAt (F : Square K (Fin n)) (j : Fin n) : Square K (Fin (n+1)) where
  left := Fin.cases (F.left j) F.left
  right := Fin.cases (F.right j) F.right
  output := Fin.cases (-F.output j) (fun i =>
    F.output i + if i = j then F.output i else 0)

theorem splitAt_correct (F : Square K (Fin n)) (h : Correct F) (j : Fin n) :
    Correct (splitAt F j) := by
  intro A B
  rw [← h A B]
  simp only [Formula.eval, Fin.sum_univ_succ, splitAt, Fin.cases_zero, Fin.cases_succ,
    smul_add, smul_neg, smul_ite, smul_zero, Finset.sum_add_distrib,
    Fintype.sum_ite_eq']
  abel

theorem splitAt_reduced [CharZero K] (F : Square K (Fin n)) (h : Reduced F) (j : Fin n) :
    Reduced (splitAt F j) := by
  intro k
  refine Fin.cases ?_ (fun i => ?_) k
  · exact ⟨(h j).1,(h j).2.1,neg_ne_zero.mpr (h j).2.2⟩
  · refine ⟨(h i).1,(h i).2.1,?_⟩
    change F.output i + (if i = j then F.output i else 0) ≠ 0
    split
    · rw [← two_smul K]
      exact smul_ne_zero two_ne_zero (h i).2.2
    · simpa using (h i).2.2

theorem refine_length [CharZero K] {m : ℕ} (hn : n ≤ m)
    (F : Square K (Fin n)) (h : Correct F) (a : Reduced F) :
    ∃ G : Square K (Fin m), Correct G ∧ Reduced G := by
  induction hn with
  | refl => exact ⟨F,h,a⟩
  | step _ ih =>
    obtain ⟨G,hG,aG⟩ := ih
    let j := (⟨0,positive_length G hG⟩ : Fin _)
    exact ⟨splitAt G j, splitAt_correct G hG j, splitAt_reduced G aG j⟩

def LowerBound (K : Type*) [Field K] (b : ℕ) : Prop :=
  ∀ n (F : Square K (Fin n)), Correct F → b ≤ n

def Exclude (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ F : Square K (Fin n), Correct F → Reduced F → False

theorem lower_iff [CharZero K] (m : ℕ) : LowerBound K (m+1) ↔ Exclude K m := by
  constructor
  · intro h F hF _
    exact Nat.not_succ_le_self m (h m F hF)
  · intro h n F hF
    by_contra! bad
    obtain ⟨t,G,ht,hG,aG⟩ := discard F hF
    rw [Fintype.card_fin] at ht
    obtain ⟨H,hH,aH⟩ := refine_length (m := m) (by omega) G hG aG
    exact h H hH aH

theorem catalogue_of_complex {b : ℕ} (h : LowerBound ℂ b) :
    ∀ n, HasRankDecomposition n → b ≤ n := by
  intro n f
  obtain ⟨F,hF⟩ := LowerBoundScalarExtension.complex_formula_of_catalogue f
  exact h n F hF

theorem both_of_exclusion (exclude : Exclude ℂ 40) :
    LowerBound ℂ 41 ∧ ∀ n, HasRankDecomposition n → 41 ≤ n := by
  have h := (lower_iff 40).mpr exclude
  exact ⟨h,catalogue_of_complex h⟩

end Rank41

#print axioms Rank41.both_of_exclusion
#print axioms Rank41.splitAt_correct
#print axioms Rank41.lower_iff
