import CubEssentialBudget

/-! # A three-dimensional kernel costs too much on a hyperplane -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ] {F : Square ℂ ι}
    {G : Square ℂ κ} {T : Submodule ℂ Mat4} {D : Submodule ℂ V}

theorem block_fibers (c : CorrectOn G T) (l : T ≤ columnsIn D)
    (d : finrank ℂ D = 3) (t : 9 ≤ finrank ℂ T) (p : finrank ℂ (pool G) ≤ 3) :
    ∀ x ∈ D, 3 ≤ finrank ℂ (fiber T x) := by
  intro x hx
  by_cases a : x = 0
  · have eq : fiber T x = ⊤ := top_unique fun w _ => (mem_fiber T).mpr
      (by rw [a,zero_vecMulVec]; exact T.zero_mem)
    rw [eq,finrank_top,dimV]
    decide
  have b := fiber_bound G D T c l hx a
  rw [d] at b
  omega

theorem small_pool (h : Correct F) (n : Fintype.card ι ≤ 40)
    (j : Inherited F G) (c : CorrectOn G T) (l : T ≤ columnsIn D)
    (d : finrank ℂ D = 3) (t : ∀ x ∈ D, 2 ≤ finrank ℂ (fiber T x))
    (a : Fintype.card κ ≤ 24)
    (b : finrank ℂ T ≤ 6 → Fintype.card κ ≤ 20)
    (q : finrank ℂ T ≤ 8 → Fintype.card κ ≤ 22) : False := by
  obtain ⟨s,m,g⟩ := inherited_rank j
  obtain ⟨u,w⟩ := family_cost c (by rw [d]; decide : 2 ≤ finrank ℂ D) t
  have p := block_bound _ _ _ l (pool_contains _ _ c)
  have f := family_hyper d t
  rw [d] at u w p
  have e : finrank ℂ (pool G) = 2 ∨ finrank ℂ (pool G) = 3 := by omega
  rcases e with e | e
  · have v := ann_dim (pool G)
    rw [e] at v
    have k := (projection_bound (turn_correct h) n
      (show finrank ℂ (ann (pool G)) = 2 from Nat.add_left_cancel v) s).2.1 (by omega)
    omega
  have j0 := projection_zero (turn_correct h) n e s (by omega)
  have z : 9 ≤ finrank ℂ T := by omega
  have high := w (block_fibers c l d z e.le)
  omega

variable [DecidableEq ι] {v : V} {s : Finset ι}

omit [Fintype ι] [DecidableEq ι] in
theorem restricted_fiber (s : Finset ι) (F : Square ℂ ι)
    (x : V) (hx : x ∈ D) : fiber (freeInputs F s) x ≤ fiber (isolated F D s) x := by
  intro w hw
  rw [mem_fiber,isolated_iff]
  exact ⟨outer_columns hx _,hw⟩

theorem Essential.not_three (e : Essential F s v) (h : Correct F)
    (n : Fintype.card ι ≤ 40)
    (t : ∀ x ∈ perp v, 2 ≤ finrank ℂ (fiber (freeInputs F s) x))
    (k : finrank ℂ (directions F s v) = 3) : False := by
  obtain ⟨m,q⟩ := (e.price h n t (Or.inr k)).2.2 k
  have u := (e.bound h n (by omega)).2.1
  obtain ⟨a,L,c,b,i⟩ := crop h (perp v) s
  have p := perp_dim e.nz
  have f := isolated_dim F (perp v) s
  have j := isolated_dim F.transpose (ann (perp v)) sᶜ
  have y := s.card_compl_add_card
  have w := ann_dim (perp v)
  rw [p] at w f
  rw [show finrank ℂ (ann (perp v)) = 1 by omega] at j
  have eq : finrank ℂ (isolated F.transpose (ann (perp v)) sᶜ) = 3 :=
    (directions_dim F s e.nz).trans k
  apply small_pool h n i b (iso_le _ _ _) p (fun x hx =>
    (t _ hx).trans (Submodule.finrank_mono (restricted_fiber s F x hx)))
  · rw [Fintype.card_fin]
    omega
  · rw [Fintype.card_fin]
    omega
  rw [Fintype.card_fin]
  omega

end Rank41.Cub

#print axioms Rank41.Cub.Essential.not_three
