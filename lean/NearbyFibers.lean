import PencilPoint

/-! # Vanishing on the nearby fibers of a pencil -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


open Filter Topology

variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {A N C : LabelRead} {x y : V}

def Generated (F : Square ℂ ι) (A N C : LabelRead) (x y : V) :=
  ∃ k, F.left k (vecMulVec x y) = 0 ∧
    ∀ M, A M = 0 → N M = 0 → F.left k M = C M

omit [Fintype ι] in
theorem Generated.at_zero (s : Generated F A N C x y) (a : A (vecMulVec x y) = 0)
    (n : N (vecMulVec x y) = 0) : C (vecMulVec x y) = 0 := by
  obtain ⟨k,h,e⟩ := s
  exact (e _ a n).symm.trans h

omit [Fintype ι] in
theorem Generated.next (s : Generated F A N C x y) {u v : V}
    (h : flags F u v ⊆ flags F x y) : Generated F A N C u v := by
  obtain ⟨k,z,e⟩ := s
  refine ⟨k,?_,e⟩
  by_contra bad
  exact (show F.left k (vecMulVec x y) ≠ 0 from h (a := Sum.inl k) bad) z

theorem Point.tangent_zero (p : Point F A N x y) (s : Generated F A N C x y) {a b : V}
    (ha : A (tangent x y a b) = 0) (hn : N (tangent x y a b) = 0) :
    C (tangent x y a b) = 0 := by
  obtain ⟨d,e,c,fr⟩ := p.toChart.frame
  refine linear_term fr C (s.at_zero p.ax p.nx) ?_
  have ev := p.along (cont_path A N x y d e a b) (cont_step y b)
    (path_zero fr a b) (step_zero _ _) (fun t => (stays fr ha hn t).1)
      (fun t => (stays fr ha hn t).2)
  filter_upwards [ev] with t ht using (s.next ht.2).at_zero ht.1.ax ht.1.nx

theorem Point.fiber (p : Point F A N x y) (s : Generated F A N C x y) {w : V}
    (a : A (vecMulVec w y) = 0) (n : N (vecMulVec w y) = 0) :
    C (vecMulVec w y) = 0 := by
  simpa [tangent] using p.tangent_zero s (a := w) (b := 0)
    (by simpa [tangent] using a) (by simpa [tangent] using n)

structure Residual (A N C : LabelRead) (x y : V) : Prop where
  col : ∀ w, C (vecMulVec w y) = 0
  row : ∀ b, C (vecMulVec x b) = 0
  along : ∀ b, ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ w,
    A (vecMulVec w (step y b t)) = 0 → N (vecMulVec w (step y b t)) = 0 →
    C (vecMulVec w b) = 0

theorem Point.residual (p : Point F A N x y) (s : Generated F A N C x y)
    (col : ∀ w, C (vecMulVec w y) = 0) : Residual A N C x y := by
  refine ⟨col,?_,?_⟩
  · intro b
    obtain ⟨d,e,c,fr⟩ := p.toChart.frame
    obtain ⟨a,n⟩ := lift_eq fr b
    simpa [tangent,col] using p.tangent_zero s a n
  intro b
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (p.move b),self_mem_nhdsWithin]
    with t ht nt
  obtain ⟨u,q,h⟩ := ht
  intro w aw nw
  have f := q.fiber (s.next h) aw nw
  rw [step,vecMulVec_add,vecMulVec_smul,map_add,map_smul,col,zero_add,smul_eq_mul] at f
  exact (mul_eq_zero.mp f).resolve_left nt

end Rank41.Pencil

#print axioms Rank41.Pencil.Point.residual
