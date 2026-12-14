import RowCapacity

/-! # A rectangular rank-sum test on a hyperplane of the inner space -/

noncomputable section
namespace Rank41
open Matrix Module RectangularCompletion CoefficientRankSum
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]

theorem hyperplane_section {y : V4 K} (hy : y ≠ 0) :
    ∃ (L : Mat K 3 4) (D : Mat K 4 3), L * D = 1 ∧ ∀ j, y ⬝ᵥ D.col j = 0 := by
  let e : (Fin 3 → K) ≃ₗ[K] perp y := LinearEquiv.ofFinrankEq _ _
    (by rw [finrank_pi,Fintype.card_fin,perp_dim hy])
  let j := (perp y).subtype.comp e.toLinearMap
  have inj : Function.Injective j := fun _ _ h => e.injective (Subtype.ext h)
  obtain ⟨p,hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨(LinearMap.toMatrix' p),(LinearMap.toMatrix' j),?_,?_⟩
  · rw [← LinearMap.toMatrix'_comp,hp,LinearMap.toMatrix'_id]
  · intro i
    have ce : (LinearMap.toMatrix' j).col i = j (Pi.single i 1) := by
      funext k
      exact LinearMap.toMatrix'_apply j k i
    rw [ce]
    exact (e (Pi.single i 1)).property

def sectionFormula (F : Square K ι) (L : Mat K 3 4) (D : Mat K 4 3) (h : L * D = 1) :
    Formula K 4 3 4 ι :=
  let P : InputPair K 4 3 4 4 := InputPair.ofRetraction L D h
  ⟨fun k => (F.left k).comp P.left,fun k => (F.right k).comp P.right,F.output⟩

theorem section_correct (F : Square K ι) (corr : Correct F)
    (L : Mat K 3 4) (D : Mat K 4 3) (h : L * D = 1) (A : Mat K 4 3) (B : Mat K 3 4) :
    (sectionFormula F L D h).eval A B = A * B := by
  change F.eval (A * L) (D * B) = _
  rw [corr,Matrix.mul_assoc,← Matrix.mul_assoc L,h,Matrix.one_mul]

omit [Fintype ι] in
theorem section_coefficient (F : Square K ι) (L : Mat K 3 4) (D : Mat K 4 3)
    (h : L * D = 1) (k : ι) (w : V4 K) (j : Fin 3) :
    (second (sectionFormula F L D h) k).mulVecLin w j =
      F.right k (vecMulVec (D.col j) w) := by
  have ex : vecMulVec (D.col j) w = ∑ m, w m • (D * Matrix.single j m (1 : K)) := by
    ext s t
    rw [Matrix.sum_apply,Finset.sum_eq_single t]
    · simp [vecMulVec_apply,Matrix.mul_apply,Matrix.single_apply,mul_ite,mul_comm]
    · intro i _ ne
      simp [Matrix.mul_apply,ne]
    · simp
  rw [ex,map_sum]
  simp only [map_smul,smul_eq_mul,mulVecLin_apply,mulVec_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_comm]
  rfl

/-- For each surviving label the lost three-dimensional direction space
may be different. -/
theorem section_rank_sum (F : Square K ι) (corr : Correct F)
    {y : V4 K} (hy : y ≠ 0) (s : Finset ι)
    (lost : ∀ k ∉ s, ∃ H : Submodule K (V4 K), 3 ≤ finrank K H ∧
      ∀ z, y ⬝ᵥ z = 0 → ∀ w ∈ H, F.right k (vecMulVec z w) = 0) :
    48 ≤ Fintype.card ι + 2*s.card := by
  classical
  obtain ⟨L,D,h,hd⟩ := hyperplane_section hy
  let G := sectionFormula F L D h
  have lo : 48 ≤ ∑ k, (second G k).rank :=
    (all_rank_sums G (section_correct F corr L D h)).2.1
  calc
    48 ≤ ∑ k, (second G k).rank := lo
    _ ≤ ∑ k : ι, (1 + if k ∈ s then 2 else 0 : ℕ) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k ∈ s
      · rw [if_pos hk]
        exact (second G k).rank_le_card_height
      rw [if_neg hk]
      obtain ⟨H,hH,kill⟩ := lost k hk
      let M := second G k
      have sub : H ≤ LinearMap.ker M.mulVecLin := by
        intro w hw
        apply LinearMap.mem_ker.mpr
        funext j
        exact (section_coefficient F L D h k w j).trans (kill _ (hd j) _ hw)
      have b := Submodule.finrank_mono sub
      change finrank K H ≤ finrank K (LinearMap.ker M.mulVecLin) at b
      have a := M.mulVecLin.finrank_range_add_finrank_ker
      change finrank K (LinearMap.range M.mulVecLin) ≤ 1 + 0
      rw [finrank_pi,Fintype.card_fin] at a
      omega
    _ = _ := by simp [Finset.sum_add_distrib,Nat.mul_comm]

end Rank41

#print axioms Rank41.section_rank_sum
