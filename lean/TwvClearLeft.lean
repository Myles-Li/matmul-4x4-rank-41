import TwvProjLift

/-! # Six further cancellations in the first slot -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


namespace Saving
variable {x y : V} (g : Saving r x y)

include g in
theorem clear_left (cov : r.Covered) {S : Finset (Fin 40)} (sm : S.card ≤ 8)
    (L : ShortMat) (J : Narrow) (id : L * J = 1)
    (off : ∀ v ∈ ray x ⊔ ray y, L *ᵥ v = 0) :
    ∃ (T : Finset (Fin 40)) (P : Narrow →ₗ[ℂ] Mat4),
      Disjoint T (S ∪ r.I) ∧ 6 ≤ T.card ∧ (∀ i ∈ T, ∀ A, r.F.left i (P A) = 0) ∧
      ∀ A, P A ∈ firstSlot r ∧ L * P A = A.transpose := by
  let D := ray x ⊔ ray y
  let Y := motion r D
  obtain ⟨p,b⟩ := g.left_lift L J id off
  have sep (M : Y) (z : ∀ i ∉ S ∪ r.I, r.F.left i M.val = 0) : M = 0 := by
    apply Subtype.ext
    apply g.clear S sm M.val M.property.1
    intro i k
    by_cases h : i ∈ r.I
    · obtain ⟨a,d⟩ := first_iff.mp M.property.2
      exact cov _ a d i (r.silent i h)
    exact z i (by simp [k,h])
  obtain ⟨T,C,d,c,z⟩ := delete_outside (S ∪ r.I)
    (fun i => (r.F.left i).comp p) (fun i => (r.F.left i).domRestrict Y) sep
  refine ⟨T,p + Y.subtype.comp C,d,c.symm ▸ motion_six r g.plane_dim,?_,?_⟩
  · intro i k A
    rw [LinearMap.add_apply,map_add]
    exact z i k A
  intro A
  refine ⟨(firstSlot r).add_mem (b A).1 (C A).property.2,?_⟩
  change L * (p A + (C A).val) = _
  rw [Matrix.mul_add,(b A).2,annihilate_columns D L off _ (C A).property.1,add_zero]

end Saving

end Rank41.Twv

#print axioms Rank41.Twv.Saving.clear_left
