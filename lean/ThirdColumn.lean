import SecondFiber

/-! # Elimination on a third inner direction -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

variable {T : Submodule ℂ Mat4} {z y w : V}

theorem plus_four {κ : Type} [Fintype κ] {G : Square ℂ κ} (h : Correct F)
    (n : Fintype.card ι ≤ 40) (g : CorrectOn G T) (j : Inherited F G)
    (d : finrank ℂ D = 2) (e : finrank ℂ D < finrank ℂ (carrier T)) :
    ∃ r : ℕ, r+4 = Fintype.card κ ∧ OriginalTable (finrank ℂ (sectionAt T D)) r := by
  obtain ⟨q,B,b,aq,nq⟩ := extra_column e
  have c : CorrectOn G (sectionAt T D) := fun M m => g M m.1
  have kill (a : V) (Y : Mat4) (m : Y ∈ sectionAt T D) : colOuter q a * Y = 0 := by
    have a' : (vecMulVec a q).transpose ∈ columnsIn (ann D) := by
      change trMat (vecMulVec a q) ∈ columnsIn (ann D)
      rw [Pencil.tr_outer]
      exact outer_columns aq a
    exact annihilate_columns D (vecMulVec a q) ((off_iff _ _).mp a') Y m.2
  have sep (v : V) (s : ∀ i, G.left i (colOuter q v) = 0) : v = 0 := by
    have z : send G (colOuter q v) B = 0 := by funext i; rw [send_apply,s,zero_mul]; rfl
    have a : out G (send G (colOuter q v) B) = vecMulVec v q * B := g B b _
    rw [z,map_zero,vecMulVec_mul,eq_comm,vecMulVec_eq_zero] at a
    exact a.resolve_right nq
  obtain ⟨r,R,m,cr,k,hk⟩ := cancel c _ kill sep
  obtain ⟨l,hl⟩ := j
  have t : Inherited F R := ⟨k.trans l,fun i => (hk i).trans (hl _)⟩
  have a := original_costs h n t cr d (show sectionAt T D ≤ columnsIn D from inf_le_right)
  rw [Fintype.card_fin] at a
  rw [dimV] at m
  exact ⟨r,m,a⟩

theorem section_strict (e : finrank ℂ D < finrank ℂ (carrier T)) :
    finrank ℂ (sectionAt T D) < finrank ℂ T := by
  apply Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left _)
  intro m
  have a : T ≤ columnsIn D := m ▸ (show sectionAt T D ≤ columnsIn D from inf_le_right)
  exact Nat.not_le.mpr e (Submodule.finrank_mono (carrier_le a))

theorem section_full (d : finrank ℂ D = 2) (e : 8 ≤ finrank ℂ (sectionAt T D)) :
    columnsIn D ≤ T := by
  have l : sectionAt T D ≤ columnsIn D := inf_le_right
  have eq := Submodule.eq_of_le_of_finrank_le l (by rw [columns_dim,d]; exact e)
  exact eq.ge.trans inf_le_left

theorem section_floor (T : Submodule ℂ Mat4)
    (d : finrank ℂ D = 2) (a : finrank ℂ (carrier T) = 3) (l : D ≤ carrier T)
    (b : 12 ≤ finrank ℂ T) : 8 ≤ finrank ℂ (sectionAt T D) := by
  have z := Submodule.eq_of_le_of_finrank_le (all_columns T)
    (by rw [columns_dim,a]; exact b)
  have u : columnsIn D ≤ T := by
    rw [z]
    exact fun _ m v => l (m v)
  rw [sectionAt,inf_eq_right.mpr u,columns_dim,d]

theorem few_labels [DecidableEq ι] (h : Correct F) (n : Fintype.card ι ≤ 40)
    (d : finrank ℂ D = 2) (s : Finset ι) (m : columnsIn D ≤ freeInputs F s) :
    s.card ≤ 8 := by
  have a := ann_dim D
  apply plane_cap F.transpose (ann D) (transpose_correct h) n s (by omega)
  intro i hi
  rintro _ ⟨v,rfl⟩
  apply ann_iff.mpr
  intro x hx
  have b : F.transpose.left i (vecMulVec v x) = 0 := by
    change F.right i (trMat (vecMulVec v x)) = 0
    rw [Pencil.tr_outer]
    exact m (outer_columns hx v) i hi
  rw [read_outer'] at b
  exact b

end Rank41.Restriction

#print axioms Rank41.Restriction.plus_four
#print axioms Rank41.Restriction.few_labels
