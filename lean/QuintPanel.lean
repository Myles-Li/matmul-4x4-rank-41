import QuintChart

/-! # A seven-dimensional ceiling for tests and their successors -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}


abbrev envelope (r : Radial 40) := r.firstPanel ⊔ r.firstPanel.map r.nextTest

namespace Case
variable (a : Case r s)
include a

theorem extra : ∃ h k : V, (h,k) ∈ r.E ∧ h ∉ r.W := by
  by_contra! m
  have le : r.H ≤ r.W := by
    intro h t
    obtain ⟨k,l⟩ := (r.H_mem h).mp t
    exact m h k l
  have j := (Submodule.finrank_mono le).trans a.counts.1.le
  rw [a.three] at j
  contradiction

theorem vanishes {C : Mat4} (m : C ∈ envelope r) {w : V} (l : w ∈ r.W) :
    C *ᵥ w = 0 := by
  obtain ⟨A,h,_,⟨B,k,rfl⟩,rfl⟩ := Submodule.mem_sup.mp m
  rw [add_mulVec,(a.rows h l).1,(a.rows k l).2,add_zero]

theorem side : envelope r ≤ rowsIn (ann r.W) := by
  intro C m z
  apply ann_iff.mpr
  intro w l
  rw [← dotProduct_mulVec,a.vanishes m l,dotProduct_zero]

theorem edge : envelope r ≤ r.edgePanel :=
  sup_le r.first_sub (by rintro _ ⟨C,m,rfl⟩;exact r.test_panel a.front.cov m)

theorem strict : envelope r < rowsIn (ann r.W) := by
  obtain ⟨h,k,t,m⟩ := a.extra
  obtain ⟨z,n,v⟩ := separate_vec m
  obtain ⟨y,hy⟩ := dot_form r.q
  have g : z ∈ ann r.W := ann_iff.mpr fun b l => (dotProduct_comm _ _).trans (v _ l)
  apply lt_of_le_not_ge a.side
  intro l
  have u := (orthMat_iff _ _).mp (a.edge (l (outer_rows y g))) _ (show
      vecMulVec r.p h - vecMulVec r.x k ∈ LinearMap.range r.edge from ⟨⟨_,t⟩,rfl⟩)
  rw [map_sub,pairing_outer,pairing_outer,outer_apply,outer_apply,dotProduct_smul,
    dotProduct_smul,← hy,← hy,r.pure.qx,smul_zero,sub_zero,smul_eq_mul,
    dotProduct_comm z h] at u
  exact (mul_ne_zero n r.pure.qp) u

theorem ceiling : finrank ℂ (envelope r) ≤ 7 := by
  have b := Submodule.finrank_lt_finrank_of_lt a.strict
  have k := row_ceiling (ann r.W)
  have d := ann_dim r.W
  rw [a.counts.1] at d
  have e : finrank ℂ (ann r.W) = 2 := Nat.add_left_cancel (n := 2) d
  exact Nat.le_of_lt_succ (b.trans_le (k.trans (by rw [e])))

theorem second : 5 ≤ finrank ℂ r.secondPanel := by
  have h := slice_codim (S := r.firstPanel) (show r.firstPanel ≤ envelope r from le_sup_left)
    r.nextTest (fun C m => Submodule.mem_sup_right (show r.nextTest C ∈
      r.firstPanel.map r.nextTest from ⟨C,m,rfl⟩))
  have l := a.counts.2.2.2.2
  have t := a.ceiling
  change _ ≤ finrank ℂ r.secondPanel + _ at h
  omega

end Case

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.ceiling
#print axioms Rank41.Radial.Quint.Case.second
