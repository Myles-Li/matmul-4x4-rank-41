import TwvPack

/-! # The row kernel contributes independent weight products -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem max_coordinate {X : Type} [AddCommGroup X] [Module ℂ X]
    (L : X →ₗ[ℂ] Words n) : ∃ x : X, ∀ i, L x i = 0 → ∀ y, L y i = 0 := by
  classical
  let I := {i : Fin n // ∃ y, L y i ≠ 0}
  let P : I → Submodule ℂ X := fun i => LinearMap.ker ((LinearMap.proj i.val).comp L)
  have proper (i) : P i ≠ ⊤ := by
    obtain ⟨y,h⟩ := i.property
    intro e
    exact h (show y ∈ P i by rw [e]; trivial)
  obtain ⟨x,h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P proper
  refine ⟨x,?_⟩
  intro i hi y
  by_contra n
  exact h ⟨i,y,n⟩ hi

theorem normal_inj (g : r.Covered) {M : Mat4} (h : M ∈ firstSlot r)
    (zero : normalRead r M = 0) : M = 0 := by
  have e : send r.F M 1 = 0 := by
    funext i
    have a := congrFun zero i
    rw [normal_eq,Pi.zero_apply,div_eq_zero_iff] at a
    have m := a.elim id (g M (first_iff.mp h).1 (first_iff.mp h).2 i)
    rw [send_apply,m,zero_mul]
    rfl
  have k := recover r.F r.correct M 1
  rw [e,map_zero,Matrix.mul_one] at k
  exact k.symm

namespace Basis
variable (b : Basis r)

theorem kernel_lower : finrank ℂ b.W ≤ finrank ℂ (LinearMap.ker b.recoverSlot) := by
  obtain ⟨N,h⟩ := max_coordinate ((normalRead r).domRestrict b.W)
  let f := ((doubled r N.val).domRestrict b.W).codRestrict (supportedOff r.I)
    (fun M => doubled_mem r M.val N.val)
  have sub : LinearMap.range f ≤ LinearMap.ker b.recoverSlot := by
    rintro _ ⟨M,rfl⟩
    exact b.zero_doubled M.property N.property
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M e
    apply Subtype.ext
    apply normal_inj b.toFrame.cov (b.W_mem.mp M.property).1
    funext i
    have z : normalRead r N.val i * normalRead r M.val i = 0 :=
      congrArg (fun s : supportedOff r.I => s.val i) e
    exact (mul_eq_zero.mp z).elim (fun n => h _ n M) id
  have u := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj] at u
  exact u

include b in
theorem bound (e : Eligible (entries r.A) (entries r.N)) : 40 + r.I.card ≤ n := by
  have h := b.cost e b.packed
  have k := b.kernel_lower
  have rank := LinearMap.finrank_range_add_finrank_ker (K := ℂ)
    (V := ↥(supportedOff r.I)) (V₂ := ArraySpace) b.recoverSlot
  have low : 40 ≤ finrank ℂ (supportedOff r.I) :=
    h.trans ((Nat.add_le_add le_rfl k).trans_eq rank)
  have d := dim_off r.I
  rw [Fintype.card_fin] at d
  omega

end Basis

end Rank41.Twv

#print axioms Rank41.Twv.Basis.kernel_lower
#print axioms Rank41.Twv.Basis.bound
