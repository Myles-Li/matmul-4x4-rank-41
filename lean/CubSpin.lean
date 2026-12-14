import CubTwentyFive

/-! # The three visible row directions already occur on the essential labels -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Square ℂ ι}
    {D H : Submodule ℂ V} {v : V} {s : Finset ι}

theorem spin_detects (h : Correct F) (s : Finset ι) (nv : v ≠ 0)
    (k : 1 ≤ finrank ℂ (directions F s v)) (H : Submodule ℂ V) :
    finrank ℂ H ≤ rk (visible (spin F) H s) := by
  obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show directions F s v ≠ ⊥ from fun e => by rw [e,finrank_bot] at k; omega)
  obtain ⟨z,hz⟩ := normalized_dot nv
  let L := (atCol v).domRestrict (columnsIn H)
  have sub : H ≤ LinearMap.range L := by
    intro w hw
    refine ⟨⟨_,outer_columns hw z⟩,?_⟩
    change vecMulVec w z *ᵥ v = w
    rw [outer_apply,dotProduct_comm,hz,one_smul]
  apply (Submodule.finrank_mono sub).trans
  apply rk_mono
  intro B e
  have b : send F (vecMulVec a v) B.val.transpose = 0 := by
    funext i
    by_cases m : i ∈ s
    · have t := congrFun e ⟨i,m⟩
      rw [send_apply,← spin_right,transpose_transpose]
      exact mul_eq_zero.mpr (Or.inr t)
    rw [send_apply,ha _ m,zero_mul]
    rfl
  have p := recover F h (vecMulVec a v) B.val.transpose
  rw [b,map_zero,vecMulVec_mul,vecMul_transpose,eq_comm,vecMulVec_eq_zero] at p
  exact p.resolve_left na

theorem support_spread (h : Correct F) (n : Fintype.card ι ≤ 40)
    (nv : v ≠ 0) (k : 1 ≤ finrank ℂ (directions F s v))
    (p : finrank ℂ H = 3) (t : Finset ι)
    (m : t ⊆ sᶜ) (a : t.card = 25)
    (q : rk (visible (turn F) (ann H) t) ≤ 1)
    (j : ∀ x ∈ perp v, ∀ w ∈ H, vecMulVec x w ∈ freeInputs F s) :
    tᶜ.card ≤ 14 := by
  have st : s ⊆ tᶜ := fun i hi => Finset.mem_compl.mpr fun l => (Finset.mem_compl.mp (m l)) hi
  obtain ⟨_,b,_,R,_,c,_,_,_,e⟩ := two_crops (spin_correct h) H tᶜ
  have y := ann_dim H
  have u : finrank ℂ (ann H) = 1 := by omega
  have l := on_line c u (iso_le _ _ _)
  have b' := isolated_dim (spin F).transpose (ann H) t
  rw [compl_compl,Fintype.card_fin] at l
  rw [u] at b'
  change rk (visible (spin F).transpose (ann H) t) ≤ 1 at q
  have w := t.card_compl_add_card
  have bound : rk (visible (spin F) H tᶜ) ≤ 3 := by omega
  have big := spin_detects h s nv k H
  have sub : isolated (spin F) H tᶜ ≤ isolated (spin F) H s := by
    intro B b
    obtain ⟨f,r⟩ := (isolated_iff _ _ _ _).mp b
    exact (isolated_iff _ _ _ _).mpr ⟨f,fun _ i => r _ (st i)⟩
  have eq := Submodule.eq_of_le_of_finrank_le sub (by
    have A := isolated_dim (spin F) H tᶜ
    have B := isolated_dim (spin F) H s
    omega)
  apply fourteen_cap h n _ (perp_dim nv)
  intro x hx
  rw [← p]
  apply Submodule.finrank_mono
  intro y hy
  have b : (vecMulVec x y).transpose ∈ isolated (spin F) H s := by
    rw [isolated_iff]
    refine ⟨?_,fun i hi => (spin_right F i _).trans (j _ hx _ hy i hi)⟩
    change trMat (vecMulVec x y) ∈ columnsIn H
    rw [tr_outer]
    exact outer_columns hy _
  intro i hi
  exact (spin_right F i _).symm.trans (((isolated_iff _ _ _ _).mp (eq.ge b)).2 i hi)

end Rank41.Cub

#print axioms Rank41.Cub.support_spread
