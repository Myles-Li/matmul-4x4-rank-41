import SeparateSupports

/-! # Pairwise rank-one differences have a common factor -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


theorem rank_one_of_nonzero {A : Mat4} (h : A.rank ≤ 1) (ne : A ≠ 0) : A.rank = 1 := by
  by_contra bad
  have eq : finrank ℂ (cols A) = 0 := by rw [dimCols]; omega
  have h0 := Submodule.finrank_eq_zero.mp eq
  exact ne (cols_zero (by rw [h0]; simp))

theorem common_side {A B : Mat4} (ha : A.rank = 1) (hb : B.rank = 1)
    (d : (B - A).rank ≤ 1) : cols A = cols B ∨ rowSpace A = rowSpace B := by
  by_cases sep : Disjoint (cols A) (cols B)
  · have q := separated_diffs sep (one_ne_zero : (1 : ℂ) ≠ 0)
    rw [one_smul] at q
    have a : rowSpace A = rowSpace (B-A) := by
      apply Submodule.eq_of_le_of_finrank_le (le_sup_left.trans q)
      rwa [dimRows,dimRows,ha]
    have b : rowSpace B = rowSpace (B-A) := by
      apply Submodule.eq_of_le_of_finrank_le (le_sup_right.trans q)
      rwa [dimRows,dimRows,hb]
    exact Or.inr (a.trans b.symm)
  · rw [Submodule.disjoint_def] at sep
    push Not at sep
    obtain ⟨u,a,b,ne⟩ := sep
    exact Or.inl ((low_range ha.le a ne).trans (low_range hb.le b ne).symm)

theorem common_coordinate {ι α β : Type} (p : ι → α) (q : ι → β)
    (rel : ∀ i j, p i = p j ∨ q i = q j) :
    (∀ i j, p i = p j) ∨ (∀ i j, q i = q j) := by
  by_cases h : ∀ i j, p i = p j
  · exact Or.inl h
  push Not at h
  obtain ⟨a,b,ab⟩ := h
  have eq := (rel a b).resolve_left ab
  have all (i) : q i = q a := by
    rcases rel i a with ia | ia
    · exact ((rel i b).resolve_left (fun ib => ab (ia.symm.trans ib))).trans eq.symm
    · exact ia
  exact Or.inr fun i j => (all i).trans (all j).symm

def OneColumn {ι : Type} (M : ι → Mat4) : Prop :=
  ∃ u : V, u ≠ 0 ∧ ∀ i, ∃ w : V, M i = vecMulVec u w

theorem same_columns {ι : Type} (M : ι → Mat4)
    (small : ∀ i, (M i).rank ≤ 1)
    (same : ∀ i j : {k // M k ≠ 0}, cols (M i) = cols (M j)) :
    OneColumn M := by
  by_cases all : ∀ i, M i = 0
  · exact ⟨Pi.single 0 1,by simp,fun i => ⟨0,by simp [all]⟩⟩
  push Not at all
  obtain ⟨i,hi⟩ := all
  have ex : ∃ w ∈ cols (M i), w ≠ 0 := by
    by_contra! no
    exact hi (cols_zero no)
  obtain ⟨u,hu,ne⟩ := ex
  refine ⟨u,ne,fun j => ?_⟩
  by_cases z : M j = 0
  · exact ⟨0,by simp [z]⟩
  have eq : cols (M i) = cols (M j) := same ⟨i,hi⟩ ⟨j,z⟩
  exact low_collinear (small j) (eq ▸ hu) ne

theorem rank_one_clique {ι : Type} (M : ι → Mat4) (small : ∀ i, (M i).rank ≤ 1)
    (diff : ∀ i j, (M j - M i).rank ≤ 1) :
    OneColumn M ∨ OneColumn (fun i => (M i).transpose) := by
  let T := {k // M k ≠ 0}
  have a (i : T) := rank_one_of_nonzero (small i) i.property
  rcases common_coordinate (fun i : T => cols (M i)) (fun i => rowSpace (M i))
    (fun i j => common_side (a i) (a j) (diff i j)) with l | r
  · exact Or.inl (same_columns M small l)
  · refine Or.inr (same_columns _ (by intro i; simpa using small i) ?_)
    intro i j
    exact r ⟨i.val,fun h => i.property (by rw [h,Matrix.transpose_zero])⟩
      ⟨j.val,fun h => j.property (by rw [h,Matrix.transpose_zero])⟩

end Rank41

#print axioms Rank41.rank_one_clique
