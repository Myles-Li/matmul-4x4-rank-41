import CohortPlaneBudget

/-! # Coefficient classes with representatives on the same labels -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} 
open CoefficientRankSum RectangularCompletion
open scoped Classical


variable {s : Finset (Fin 40)}

def known (t : Twv.Frame r) (s : Finset (Fin 40)) : Submodule ℂ (Datum 40) :=
  t.sliceSpace ⊓ ⨅ a : V, (classes r s).comap ((Slc.project r.F r.i r.j).comp
    ((LinearMap.applyₗ a).comp (LinearMap.fst ℂ (V →ₗ[ℂ] Words 40) Twv.Form)))

theorem known_iff {u : Datum 40} :
    u ∈ known t s ↔ u ∈ t.sliceSpace ∧ ∀ a, Slc.project r.F r.i r.j (u.1 a) ∈ classes r s := by
  simp only [known,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap]
  exact Iff.rfl

theorem budget_of_eq (g : System t) (p : r.I ⊆ s) (h : known t s = t.sliceSpace) :
    Budget r.F s := by
  apply classes_budget p g.two
  apply (FrameSum.fourteen t g.dim).trans
  apply Submodule.finrank_mono
  rintro _ ⟨C,rfl⟩
  rw [FrameSum.projected,LinearMap.comp_apply,FrameSum.total,LinearMap.sum_apply,map_sum]
  apply Submodule.sum_mem
  intro i _
  have k : t.base (C (Seven.axis i)) ∈ known t s := h.ge (Chart.all_base _ g)
  exact (known_iff.mp k).2 (Seven.axis i)

structure Shares (r : Radial 40) (Z : Tensor 40) (s : Finset (Fin 40)) : Prop where
  anchors : r.I ⊆ s
  word : ∃ w : Words 40, Carries r.F r.i r.j Z w ∧ ∀ i ∉ r.I, (w i ≠ 0 ↔ i ∈ s)

theorem Shares.stack_mem (cov : r.Covered) {Z : Tensor 40} (a : Shares r Z s) (M : firstSlot r) :
    Slc.project r.F r.i r.j (stack M.val Z) ∈ classes r s := by
  obtain ⟨w,b,c⟩ := a.word
  have k : Twv.diag r.F M.val w ∈ native r s := by
    apply (Rank41.off_iff _ _).mpr
    intro i h
    change r.F.left i M.val * w i = 0
    by_cases m : i ∈ r.I
    · have l := first_iff.mp M.property
      rw [cov _ l.1 l.2 i (r.silent _ m),zero_mul]
    have j := Finset.mem_compl.mp ((Finset.mem_union.mp h).resolve_right m)
    rw [not_not.mp (mt (c i m).mp j),mul_zero]
  refine ⟨_,k,?_⟩
  have z : Slc.project r.F r.i r.j (ev r.F r.i r.j (blocks r.F M.val Z)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  rw [b _ (first_iff.mp M.property),map_add,z,zero_add]

end Rank41.Ten

#print axioms Rank41.Ten.budget_of_eq
#print axioms Rank41.Ten.Shares.stack_mem
