import SingleFlag
import InnerDuality

/-! # A general point of the enlarged formula -/

noncomputable section
namespace Rank41.Three
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Restriction Pencil Filter Topology


variable {n : ℕ} {F : Square ℂ (Fin n)} {i j : Fin n} {I : Finset (Fin n)} {β k : V}
    {x y d e c : V}

theorem low_at (β : V) (nv : β ≠ 0) (l : LabelRead)
    (off : ∀ B ∈ columnsIn (perp β), l B = 0) : (entries l).rank ≤ 1 := by
  have a : cols (entries l) ≤ ann (perp β) := by
    rintro _ ⟨v,rfl⟩
    apply ann_iff.mpr
    intro u hu
    change (entries l *ᵥ v) ⬝ᵥ u = 0
    rw [dotProduct_comm,← read_outer]
    exact off _ (outer_columns hu _)
  have b := ann_dim (perp β)
  rw [perp_dim nv] at b
  have f := Submodule.finrank_mono a
  rw [dimCols] at f
  exact f.trans (Nat.le_of_add_le_add_left (a := 3) b.le)

structure Placed (F : Square ℂ (Fin n)) (i j : Fin n) (I : Finset (Fin n)) (β k : V)
    (x y d e c : V) : Prop where
  frame : Frame (F.left i) (F.left j) x y d e c
  good : Good F i y
  high : 2 ≤ (entries (F.left i)).rank
  first : i ∉ I
  last : j ∈ I
  hit : F.left j (vecMulVec k y) ≠ 0
  inside : x ∈ perp β
  third : d ∈ perp β
  keeps : ∀ l, l ∉ I → Independent F i l → F.left l (vecMulVec x y) ≠ 0

theorem Patch.placed (p : Patch F I β k) (n₀ : n < 64) :
    ∃ i j x y d e c, Placed F i j I β k x y d e c := by
  have nb : β ≠ 0 := by intro h; simpa [h] using p.unit
  have nk : k ≠ 0 := by intro h; simpa [h] using p.unit
  obtain ⟨i,h⟩ := high_read F p.correct (by simpa)
  have hi : 2 ≤ (entries (F.left i)).rank := h
  have q : i ∉ I := fun t => Nat.not_le.mpr h (low_at _ nb _ (p.off i t))
  obtain ⟨y,g⟩ := regular_single F i hi
  obtain ⟨a,b,ha,ab,m⟩ := bare_flag g hi
  obtain ⟨f,hf⟩ := g.one
  have ny : y ≠ 0 := by intro z; simp [z] at hf
  obtain ⟨j,hj⟩ : ∃ j, F.left j (vecMulVec k y) ≠ 0 := by
    by_contra! bad
    exact vecMulVec_ne_zero nk ny (left_separates F p.correct _ bad)
  have t : j ∈ I := by_contradiction fun e => hj (p.base j e _)
  let u := (F.left j (vecMulVec k y))⁻¹
  refine ⟨i,j,projectV β k a,y,projectV β k f,u • k,b,⟨?_,?_,?_,?_,?_,?_,?_⟩,
    g,hi,q,t,hj,p.mem a,p.mem f,?_⟩
  · exact (p.same q a y).trans ha
  · exact p.off j t _ (outer_columns (p.mem a) _)
  · exact (p.same q f y).trans hf
  · exact p.off j t _ (outer_columns (p.mem f) _)
  · rw [smul_vecMulVec,map_smul,p.base _ q,smul_zero]
  · rw [smul_vecMulVec,map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ hj
  · exact (p.same q a b).trans_ne ab
  · intro l hl i
    exact (p.same hl a y).trans_ne (m l i)

end Rank41.Three

#print axioms Rank41.Three.Patch.placed
