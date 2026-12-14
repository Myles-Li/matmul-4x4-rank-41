import PlaneScreens

/-! # The rank-sum obstruction on the two exceptional planes -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open Filter Topology

open CoefficientRankSum RectangularCompletion


variable {A N : LabelRead}
theorem screens_wide (F : Square ℂ (Fin 40)) (h : Correct F) (I : Finset (Fin 40))
    (two : I.card = 2) (p : Nice A N) (low : ∀ i ∉ I, ∀ x,
      finrank ℂ ((pencilImage A N x).map (readoff (F.right i))) ≤ 1) : False := by
  classical
  have u : 3 ≤ finrank ℂ (supportSpace A N) :=
    p.high.trans (Submodule.finrank_mono (show cols (entries A) ≤ supportSpace A N from le_sup_left))
  have up (i) (hi : i ∉ I) (w : 2 ≤ finrank ℂ ((supportSpace A N).map (readoff (F.right i)))) :=
    screen_kernel p _ (low i hi) w
  obtain ⟨j,hj,z⟩ : ∃ j ∉ I, 2 ≤ finrank ℂ ((supportSpace A N).map (readoff (F.right j))) := by
    by_contra! t
    exact low_all F h I two _ u (fun i l => Nat.le_of_lt_succ (t i l))
  obtain ⟨hi,c,hc,_⟩ := up j hj z
  have full : supportSpace A N = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
    (by rw [finrank_top,dimV,hi])
  obtain a | ⟨a,b,ha,hb,q⟩ := two_members p.high full p.diff
  · exact (a c).ne hc.symm
  let D := cols (entries N - a • entries A)
  let E := cols (entries N - b • entries A)
  let S := masked F D ∪ masked F E
  have small : S.card ≤ 16 := (Finset.card_union_le _ _).trans
    (Nat.add_le_add (masked_bound F h ha) (masked_bound F h hb))
  have typ (i) (li : i ∉ I) (m : 2 ≤ (second F i).rank) :
      i ∈ S ∧ (second F i).rank ≤ 2 := by
    have rm : finrank ℂ (LinearMap.range (readoff (F.right i))) = (second F i).rank :=
      dimRows (entries (F.right i))
    obtain ⟨_,d,hd,l⟩ := up i li (by rw [full,Submodule.map_top,rm]; exact m)
    have t := (readoff (F.right i)).finrank_range_add_finrank_ker
    rw [rm,dimV] at t
    have k := Submodule.finrank_mono l
    rw [dimCols,hd] at k
    refine ⟨Finset.mem_union.mpr ?_,(show ∀ a b : ℕ, a+b=4 → 2 ≤ b → a ≤ 2 by intros;omega) _ _ t k⟩
    rcases q d hd.le with rfl | rfl
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩)
    exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩)
  have tot := (all_rank_sums F h).2.1
  have ht : ∑ i, (second F i).rank ≤ ∑ i : Fin 40,
      (1 + (if i ∈ I then 3 else 0) + (if i ∈ S then 1 else 0) : ℕ) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases a : i ∈ I
    · rw [if_pos a]
      exact (matrix_rank_cap _).trans (Nat.le_add_right _ _)
    rw [if_neg a]
    by_cases g : 2 ≤ (second F i).rank
    · obtain ⟨x,m⟩ := typ _ a g
      rw [if_pos x]
      exact m
    omega
  have m := tot.trans ht
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Finset.sum_ite_mem,Finset.univ_inter,nsmul_eq_mul,Nat.cast_id,mul_one,two] at m
  omega

end Rank41.Pencil

#print axioms Rank41.Pencil.screens_wide
