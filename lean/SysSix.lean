import SysFullBlock

/-! # The six-dimensional complementary rectangle -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Pencil
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {F : Square ℂ ι} {G : Square ℂ κ} {D H : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y z w a b : V}

open Cub
variable [DecidableEq ι] {s u : Finset ι}

omit [Fintype ι] in
theorem visible_delete (F : Square ℂ ι) (D : Submodule ℂ V) (l : s ⊆ u) :
    rk (visible F D u) + s.card ≤ rk (visible F D s) + u.card := by
  let A := visible F D s
  let B := visible F D (u \ s)
  have lo : rk (visible F D u) ≤ rk (A.prod B) := by
    apply rk_mono
    intro x h
    funext i
    by_cases p : i.val ∈ s
    · exact congrFun (show A x = 0 from congrArg Prod.fst h) ⟨_,p⟩
    exact congrFun (show B x = 0 from congrArg Prod.snd h) ⟨_,Finset.mem_sdiff.mpr ⟨i.property,p⟩⟩
  have q := Submodule.finrank_le (LinearMap.range B)
  rw [finrank_pi,Fintype.card_coe,Finset.card_sdiff_of_subset l] at q
  have k := Finset.card_le_card l
  change rk (visible F D u) + s.card ≤ rk A + u.card
  have t := lo.trans ((rk_prod A B).trans (Nat.add_le_add_left q _))
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem complete_words (p : Point (retain F s) D T x y)
    (c : CorrectOn (retain F s) T)
    (d : finrank ℂ D = 2)
    (live : ∀ i, (retain F s).right i (vecMulVec x y) ≠ 0) :
    rk (visible F.transpose (ann D) s) + 8 ≤ rk (Xword (retain F s) x y) := by
  let L := Xword (retain F s) x y
  let K := LinearMap.ker L
  have j : Function.Injective (trMat.domRestrict K) := by
    intro M N e
    exact Subtype.ext (transpose_injective e)
  have a : LinearMap.range (trMat.domRestrict K) ≤ isolated F.transpose (ann D) s := by
    rintro _ ⟨M,rfl⟩
    apply (isolated_iff _ _ _ _).mpr
    refine ⟨(off_iff _ _).mpr (fun _ h => p.hits c M.property h),?_⟩
    intro i hi
    change F.left i M.val.transpose.transpose = 0
    rw [transpose_transpose]
    let k : ↥s := ⟨i,hi⟩
    exact (mul_eq_zero.mp (congrFun (show L M.val = 0 from M.property) k)).resolve_right (live k)
  have b := Submodule.finrank_mono a
  rw [LinearMap.finrank_range_of_inj j] at b
  have q := L.finrank_range_add_finrank_ker
  rw [dimM] at q
  have h := ann_dim D
  have t := isolated_dim F.transpose (ann D) s
  rw [show finrank ℂ (ann D) = 2 by omega] at t
  change rk (visible F.transpose (ann D) s) + 8 ≤ finrank ℂ (LinearMap.range L)
  exact (show ∀ i j k r : ℕ, i ≤ j → k + i = 16 → r + j = 4*2 → r+8 ≤ k
    by intros; omega) _ _ _ _ b q t

theorem whole_contradiction (h : Correct F) (n : Fintype.card ι ≤ 40)
    (d : finrank ℂ D = 2) (e : finrank ℂ H = 3)
    (big : 25 ≤ s.card) (small : s.card ≤ 21 + rk (visible F.transpose (ann D) s))
    (c : CorrectOn (retain F s) T)
    (l : ∀ x ∈ D, ∀ y ∈ H, vecMulVec x y ∈ T)
    (live : ∀ i, ∃ x ∈ D, ∃ y ∈ H, (retain F s).right i (vecMulVec x y) ≠ 0) :
    False := by
  obtain ⟨x,y,p,t,w⟩ := full_essential (retain F s) d e l live
  have a := (p.tests c d.ge (by omega)).2 t
  have b := complete_words p c d w
  have r := large_output h n d e big c l
  have k := word_budget p c
  rw [Fintype.card_coe] at k
  omega

theorem no_six (h : Correct F) (n : Fintype.card ι ≤ 40)
    (d : finrank ℂ D = 2) (m : 13 ≤ s.card)
    (q : rk (visible F D s) ≤ 2)
    (p : 6 ≤ rk (visible F.transpose (ann D) sᶜ)) : False := by
  have l := isolated_dim F D s
  rw [d] at l
  have t : 6 ≤ finrank ℂ (isolated F D s) := by omega
  obtain ⟨r,G,a,c,j⟩ := crop h D s
  have o := (original_costs h n j c d (iso_le _ _ _)).2.2 t
  rw [Fintype.card_fin] at o
  have b := s.card_compl_add_card
  have nb : Fintype.card ι = 40 := by omega
  obtain ⟨H,e,f⟩ := full_plane c d (iso_le _ _ _) t (by rw [Fintype.card_fin]; omega)
  let Z := Finset.univ.filter (fun i => ∀ x ∈ D, ∀ y ∈ H, F.right i (vecMulVec x y) = 0)
  have sub : s ⊆ Z := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ hx _ hy =>
      ((isolated_iff _ _ _ _).mp (f _ hx _ hy)).2 _ hi⟩
  have g : ∀ x ∈ D, ∀ y ∈ H, vecMulVec x y ∈ isolated F D Z := by
    intro x hx y hy
    exact (isolated_iff _ _ _ _).mpr ⟨outer_columns hx _,fun _ hi =>
      (Finset.mem_filter.mp hi).2 _ hx _ hy⟩
  have w := family_columns (T := isolated F D Z) (m := 3) d (fun x hx =>
    e.ge.trans (Submodule.finrank_mono (show H ≤ fiber (isolated F D Z) x from
      fun _ hy => g x hx _ hy)))
  have i := isolated_dim F D Z
  rw [d] at i
  have u := (projection_bound h n d Z).2.1
  have y := Z.card_compl_add_card
  have high : 25 ≤ Zᶜ.card := by omega
  have k := visible_delete F.transpose (ann D) (show Zᶜ ⊆ sᶜ from
    fun i hi => Finset.mem_compl.mpr (fun hi' => Finset.mem_compl.mp hi (sub hi')))
  apply whole_contradiction h n d e high (by omega) _ g
  · intro i
    by_contra! bad
    exact Finset.mem_compl.mp i.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩)
  intro B hb M
  apply retain_eval _ h
  intro i hi
  exact Or.inr (((isolated_iff _ _ _ _).mp hb).2 _ (Finset.notMem_compl.mp hi))

end Rank41.Restriction

#print axioms Rank41.Restriction.no_six
