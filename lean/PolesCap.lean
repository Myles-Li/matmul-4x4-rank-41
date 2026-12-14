import PolesRow

/-! # Two different row groups use four labels each -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil Restriction CoefficientRankSum RectangularCompletion
open scoped Classical

theorem same_group {v w : V} (k : w ∈ ray v) (nw : w ≠ 0) :
    group r w = group r v := by
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp k
  have na : a ≠ 0 := fun e => nw (by rw [e,zero_smul])
  ext i
  simp only [mem_group,Along,smul_dotProduct,smul_eq_zero,or_iff_right na]

theorem group_disjoint {v w : V} (nv : v ≠ 0) (nw : w ≠ 0)
    (e : group r v ≠ group r w) : Disjoint (group r v) (group r w) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨_,ne,p⟩ := mem_group.mp hi
  have q := (mem_group.mp hj).2.2
  have a : w ∉ ray v := fun m => e (same_group m nw).symm
  obtain ⟨d,_,m⟩ := Pencil.tests nv a
  obtain ⟨u,s⟩ := p.factor nv
  have h (x : V) : u x = 0 := by
    have k := s (vecMulVec x d)
    rw [outer_apply,m.ad,one_smul,q _ _ ((dotProduct_comm _ _).trans m.nd)] at k
    exact k.symm
  exact ne (LinearMap.ext fun M => (s M).trans (h _))

theorem row_plane (size : n ≤ 40) {v w : V} (nv : v ≠ 0) (nw : w ∉ ray v) :
    (group r v ∪ group r w).card ≤ 8 := by
  let D := ray v ⊔ ray w
  have low := Submodule.finrank_lt_finrank_of_lt
    (show ray v < D from lt_of_le_of_ne le_sup_left (fun e => nw
      (e.ge (Submodule.mem_sup_right (in_ray w)))))
  rw [show finrank ℂ (ray v) = 1 from finrank_span_singleton nv] at low
  have d : finrank ℂ D = 2 := le_antisymm (dim_plane _ _) low
  have e (i : Fin n) : first (spin r.F).transpose i = entries (r.F.right i) := by
    rw [first_entries]
    exact congrArg entries (LinearMap.ext (spin_right r.F i))
  apply plane_cap (spin r.F).transpose D (transpose_correct (spin_correct r.correct))
    (by simpa using size) _ d
  intro i hi
  rw [e]
  rintro _ ⟨x,rfl⟩
  rcases Finset.mem_union.mp hi with m|m
  · exact Submodule.mem_sup_left ((mem_group.mp m).2.2.axis x)
  exact Submodule.mem_sup_right ((mem_group.mp m).2.2.axis x)

namespace Row
variable {s t : Finset (Fin n)} (p : Row r s) (q : Row r t)
include p q

theorem disj (e : s ≠ t) : Disjoint s t := by
  rw [p.eq,q.eq] at e ⊢
  exact group_disjoint p.nv q.nv e

theorem cap (size : n ≤ 40) (e : s ≠ t) : s.card + t.card ≤ 8 := by
  rw [← Finset.card_union_of_disjoint (p.disj q e),p.eq,q.eq]
  apply row_plane size p.nv
  intro h
  exact e (p.eq.trans ((same_group h q.nv).symm.trans q.eq.symm))

theorem exact_four (size : n ≤ 40) (g : r.Covered)
    (a : Eligible (entries r.A) (entries r.N)) (e : s ≠ t) : s.card = 4 := by
  have j := p.cap q size e
  have l := p.four g a
  have h := q.four g a
  omega

end Row

end Rank41.Poles

#print axioms Rank41.Poles.Row.exact_four

