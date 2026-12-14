import PolesColumn

/-! # At most nine labels have a one-dimensional common-column restriction -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil Restriction CoefficientRankSum RectangularCompletion
open scoped Classical

variable {F : Square ℂ (Fin n)} {s : Finset (Fin n)} {z : V}

theorem low_axis (p : Sharp F z) (small : rk (Cub.reads F s z) ≤ 1)
    (d : ∀ i ∈ s, rk (axisMap F i) ≤ 1) :
    ∃ v : V, v ≠ 0 ∧ ∀ i ∈ s, ∀ x, axisMap F i x ∈ ray v := by
  by_cases h : ∀ i ∈ s, axisMap F i z = 0
  · refine ⟨Pi.single 0 1,by simp,?_⟩
    intro i hi x
    have e := p.sees (i := i) (fun y => by rw [axis_value,h i hi,dotProduct_zero])
    simp [axisMap,e]
  push Not at h
  obtain ⟨i,hi,ne⟩ := h
  refine ⟨_,ne,?_⟩
  intro j hj x
  have t : axisMap F j z ∈ ray (axisMap F i z) := by
    by_contra m
    obtain ⟨_,_,a⟩ := tests ne m
    exact test_pair p small hi hj a
  by_cases b : axisMap F j z = 0
  · have e := p.sees (i := j) (fun y => by rw [axis_value,b,dotProduct_zero])
    simp [axisMap,e]
  have l : LinearMap.range (axisMap F j) ≤ ray (axisMap F j z) :=
    (Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (show axisMap F j z ∈ LinearMap.range (axisMap F j) from ⟨_,rfl⟩))
      ((d j hj).trans (finrank_span_singleton b).ge)).ge
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr t (l ⟨x,rfl⟩)

theorem on_fixed_row {v : V} {i : Fin n} (h : ∀ x, axisMap F i x ∈ ray v)
    {A : Mat4} (a : A ∈ columnsIn (perp v)) : (spin F).right i A = 0 := by
  rw [sum_columns A,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [← transpose_transpose (vecMulVec _ _),spin_right,transpose_vecMulVec,axis_value]
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (h (Pi.single j 1))
  rw [← hc,dotProduct_smul,dotProduct_comm,show v ⬝ᵥ A *ᵥ Pi.single j 1 = 0 from a _,smul_zero]

theorem column_few (g : Correct F) (size : n ≤ 40)
    (p : Sharp F z) (small : rk (Cub.reads F s z) ≤ 1) :
    s.card ≤ 9 := by
  have num : Fintype.card (Fin n) ≤ 40 := by simpa using size
  by_cases d : ∀ i ∈ s, rk (axisMap F i) ≤ 1
  · obtain ⟨v,nv,h⟩ := low_axis p small d
    have e : Rank41.visible (spin F) (perp v) s = 0 := by
      apply LinearMap.ext
      intro A
      exact funext fun i => on_fixed_row (h i i.property) A.property
    have k : rk (Rank41.visible (spin F) (perp v) s) = 0 := by
      rw [e,rk,LinearMap.range_zero,finrank_bot]
    exact (line_budget (spin_correct g) num s (perp_dim nv) (by omega)).2 k |>.trans (by decide)
  push Not at d
  obtain ⟨i,hi,r⟩ := d
  let D := perp (Pi.single 0 1 : V)
  have dD : finrank ℂ D = 3 := perp_dim (by simp)
  let L := (F.right i).domRestrict (columnsIn D)
  have a : rk (Rank41.visible F D s) ≤ rk L := by
    apply rk_mono
    intro A e
    funext j
    obtain ⟨c,h⟩ := high_axis p small hi r j j.property
    change F.right j A.val = 0
    rw [h,LinearMap.smul_apply,show F.right i A.val = 0 from e,smul_zero]
  have l := Submodule.finrank_le (LinearMap.range L)
  rw [finrank_self] at l
  have q := a.trans l
  exact (line_budget g num s dD (q.trans (by decide))).1.trans (by omega)

end Rank41.Poles

#print axioms Rank41.Poles.column_few

