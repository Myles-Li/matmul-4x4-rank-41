import PureTangent

/-!
# The simultaneous tangent bound
The gap has dimension at least five. Consequently every regular
incidence has at most r-33 silent labels when r ≤ 35.
This gives unconditional lower bounds over ℂ and over ℚ.
-/

noncomputable section
namespace Rank41
open Matrix Module Incidence
variable {ι : Type*} [Fintype ι] {F : Square ℂ ι} {i j : ι} {x y d e c p : V}
  {q : V →ₗ[ℂ] ℂ} {I : Finset ι}

theorem saturated_pure (h : Correct F) (g : GeneralPoint F i j x y d e c)
    (P : Pure (F.left i) (F.left j) x y d e p q)
    (sil : Silent F (vecMulVec x y) I) (small : finrank ℂ (gap F (vecMulVec x y) I) ≤ 4)
    {u v : V} (hu : F.left i (vecMulVec x u) ≠ 0) (rows : FreeRows y u v)
    (B : M4 ℂ) (joint : vecMul y B = 0 ∧ vecMul u B = 0 ∧ vecMul v B = 0) :
    defect F (vecMulVec x y) (vecMulVec p y) B = 0 := by
  obtain ⟨ha,hn⟩ := lift_eq g.toFrame u
  let T := tangent x y (lift (F.left i) (F.left j) x d e v) v
  let L := defect F (vecMulVec x y)
  have step (k : ℂ) (hk : k ≠ 0) :
      L T B + k • L (vecMulVec p y) B = 0 := by
    have z := (joint_saturation h g.toFrame.left_ne g.toFrame.right_ne sil small
      (Pure.apart g.toFrame P hu v hk) rows (g.inactive _ _ ha hn)
      (g.shift_respects P v k) B joint.1 joint.2.1 joint.2.2).2
    rw [mixed_shift,defect_add,defect_smul] at z
    exact z
  have z₁ := step 1 one_ne_zero
  have z₂ := step 2 two_ne_zero
  rw [one_smul] at z₁
  rw [two_smul,← add_assoc,z₁,zero_add] at z₂
  exact z₂

theorem gap_ge_five (h : Correct F) (g : GeneralPoint F i j x y d e c)
    (sil : Silent F (vecMulVec x y) I) : 5 ≤ finrank ℂ (gap F (vecMulVec x y) I) := by
  by_contra! bad
  have small : finrank ℂ (gap F (vecMulVec x y) I) ≤ 4 := by omega
  obtain ⟨p,q,P⟩ := Pure.choose g.toFrame
  obtain ⟨B,hB,f⟩ := pure_nonzero h g.toFrame.left_ne g.toFrame.right_ne g.detects
    (Pure.independent P) (g.pure_respects P)
  obtain ⟨u,v,r,hu,_⟩ :=
    choose_rows (evalRow (F.left i) x) g.toFrame.right_ne g.ax g.step
  obtain ⟨U,V,W,eq,r₁,r₂,r₃⟩ := r.split B hB
  have first := saturated_pure h g P sil small g.step r.bd U r₁
  have second := saturated_pure h g P sil small g.step r.bk V r₂
  have third := saturated_pure h g P sil small hu r.dk W r₃
  apply f
  rw [← eq,map_add,map_add,first,second,third,add_zero,add_zero]

theorem silent_count (h : Correct F) (g : GeneralPoint F i j x y d e c)
    (hs : I.card < 4) (sil : Silent F (vecMulVec x y) I) :
    33 + I.card ≤ Fintype.card ι := by
  have ub := gap_bound h g.toFrame.left_ne g.toFrame.right_ne g.detects hs sil
  have lb := gap_ge_five h g sil
  omega

/-- The first unconditional lower bound here obtained by tangent arguments. -/
theorem lower35 : LowerBound ℂ 35 := by
  intro r G h
  by_cases hr : 64 ≤ r
  · omega
  obtain ⟨i,j,x,y,d,e,c,g⟩ := choose_general_point G h (by simpa using Nat.lt_of_not_ge hr)
  have ne : i ≠ j := fun he => g.toFrame.distinct (congrArg G.left he)
  have size : ({i,j} : Finset (Fin r)).card = 2 := by simp [ne]
  have z : Silent G (vecMulVec x y) {i,j} := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact g.ax
    · exact g.nx
  simpa [size] using silent_count h g (by rw [size]; decide) z

theorem rational35 :
    ∀ r, OMA.S_aist_rank_4x4_matrix_multiplication_char0.HasRankDecomposition r → 35 ≤ r :=
  catalogue_of_complex lower35

end Rank41

#print axioms Rank41.gap_ge_five
#print axioms Rank41.silent_count
#print axioms Rank41.lower35
#print axioms Rank41.rational35
