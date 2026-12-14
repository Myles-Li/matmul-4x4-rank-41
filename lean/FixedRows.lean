import AnchorRows

/-! # The normalized row correspondence is independent of the chart -/

noncomputable section
namespace Rank41.Radial.Six
open Module Matrix Rank41.Incidence

open Pencil Restriction
variable {n : ℕ} {r s : Radial n} {a : Fin 6 → V} (p : r.Six a)

include p


theorem weight_fixed (q : s.Six a) (i : Fin 6) (h : i.val < 3) :
    p.weight i = q.weight i := by
  have ex : ∃ j k : Fin 6, j.val < 3 ∧ k.val < 3 ∧ j ≠ i ∧ k ≠ i ∧ k ≠ j := by
    by_cases h0 : i = 0
    · exact ⟨1,2,by omega⟩
    by_cases h1 : i = 1
    · exact ⟨0,2,by omega⟩
    exact ⟨0,1,by omega⟩
  obtain ⟨j,k,m,n,u,v,e⟩ := ex
  obtain ⟨x,f,g,l,w⟩ := p.isolate (i := 4) (j := j) (k := k) (l := i)
    (by omega) (Ne.symm u) (Ne.symm v)
  obtain ⟨y,b⟩ := p.linked_exists f
  obtain ⟨z,c⟩ := q.linked_exists f
  have yz := p.anchor_unique q b c e m n g l
  apply mul_right_cancel₀ w
  rw [← p.link_values b i (by omega),← q.link_values c i (by omega),yz]

theorem fixed (q : s.Six a) {x y z : V} (u : p.Linked x y) (v : q.Linked x z) : y = z := by
  have w (i : Fin 6) (h : i.val < 3) : a i ⬝ᵥ (y - z) = 0 := by
    rw [dotProduct_sub,p.link_values u _ (by omega),q.link_values v _ (by omega),
      p.weight_fixed q i h,sub_self]
  rw [← sub_eq_zero]
  exact p.four_zero (i := 0) (j := 1) (k := 2) (l := 5) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (w 0 (by decide))
    (w 1 (by decide)) (w 2 (by decide)) (by
      rw [dotProduct_sub,(p.link_anchors u).2.1,(q.link_anchors v).2.1,sub_self])

def front := r.gapInput (p.t 4)
def back := p.factor • r.gapInput (p.t 5)

theorem row_link (B : r.pairSpace) (x : V) :
    p.Linked (vecMul x (p.front B)) (vecMul x (p.back B)) := by
  refine ⟨_,_,r.paired_rows (r.mate_eq B) x,?_,?_⟩
  · change _ = vecMul x (r.mate B - p.t 4 • B.val)
    rw [vecMul_sub,vecMul_smul]
  change _ = vecMul x (p.factor • (r.mate B - p.t 5 • B.val))
  rw [vecMul_smul,vecMul_sub,vecMul_smul]

theorem meet (q : s.Six a) : ∃ B : r.pairSpace, ∃ D : s.pairSpace,
    p.front B = q.front D ∧ p.front B ≠ 0 ∧ p.back B = q.back D := by
  have left : LinearMap.range p.front ≤ rowsIn (perp (a 4)) := by
    rintro _ ⟨B,rfl⟩ z
    exact (p.link_anchors (p.row_link B z)).1
  have right : LinearMap.range q.front ≤ rowsIn (perp (a 4)) := by
    rintro _ ⟨B,rfl⟩ z
    exact (q.link_anchors (q.row_link B z)).1
  have small := row_ceiling (perp (a 4))
  rw [perp_dim (p.nz 4)] at small
  have b : 7 ≤ finrank ℂ (LinearMap.range p.front) := by
    unfold front
    rw [LinearMap.finrank_range_of_inj (r.gap_inj (p.t 4))]; exact p.many
  have c : 7 ≤ finrank ℂ (LinearMap.range q.front) := by
    unfold front
    rw [LinearMap.finrank_range_of_inj (s.gap_inj (q.t 4))]; exact q.many
  obtain ⟨_,⟨B,rfl⟩,⟨D,h⟩,n⟩ := cross_nonzero left right (by omega)
  refine ⟨B,D,h.symm,n,Matrix.vecMul_injective ?_⟩
  funext z
  have k := q.row_link D z
  rw [h] at k
  exact p.fixed q (p.row_link B z) k

end Rank41.Radial.Six

#print axioms Rank41.Radial.Six.weight_fixed
#print axioms Rank41.Radial.Six.meet
