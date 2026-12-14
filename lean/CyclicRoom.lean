import CyclicDerivative

/-! # The cost of independent first differences -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}

variable {r : Radial 40} {m : Model X y} {v : V}

namespace Root
variable (b : Root m v)

include b in
theorem unit : y ⬝ᵥ v = 1 :=
  Rows.single_unit b.pure (fun e => b.nonzero (by rw [e];rfl))

theorem orthogonal {g : (Target X)} (t : b.Tangent g) : y ⬝ᵥ b.direction g = 0 := by
  have h : (y ⬝ᵥ b.direction g) • b.eta =
      m.dual.T y (b.point g) - (y ⬝ᵥ v) • b.point g := by
    rw [m.dual.expand_T,dotProduct,dotProduct,Finset.sum_smul,Finset.sum_smul,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_smul,← smul_smul,← smul_sub,← m.dual.step_eq,b.step_point t]
  rw [m.dual.unit,b.unit,one_smul,sub_self] at h
  exact (smul_eq_zero.mp h).resolve_right b.nz

variable (w : Rows r m)

theorem room (p : b.h ∈ w.image) (t : ∀ g ∈ w.image, b.Tangent g) :
    finrank ℂ (w.missing b.eta) + 4 * finrank ℂ (w.image.map b.direction) ≤ 12 := by
  let W := w.image.map b.direction
  have l : ann W ⊓ perp v < ann W := by
    refine lt_of_le_not_ge inf_le_left fun k => ?_
    have h : y ∈ ann W := by
      apply ann_iff.mpr
      rintro _ ⟨g,h,rfl⟩
      exact b.orthogonal (t g h)
    have j : v ⬝ᵥ y = 0 := (k h).2
    rw [dotProduct_comm,b.unit] at j
    exact one_ne_zero j
  have sub : w.missing b.eta ≤ rowsIn (ann W ⊓ perp v) := by
    intro M a u
    constructor
    · apply ann_iff.mpr
      rintro _ ⟨g,h,rfl⟩
      rw [← dotProduct_mulVec,b.blocks w p h (t g h) M a,dotProduct_zero]
    change v ⬝ᵥ vecMul u M = 0
    have k : M *ᵥ v = 0 := by
      obtain ⟨f,⟨mf,_⟩,rfl⟩ := a
      change (f b.eta).val *ᵥ v = 0
      rw [← m.dual.local_eval f b.eigen,LinearMap.mem_ker.mp mf];rfl
    rw [dotProduct_comm,← dotProduct_mulVec,k,dotProduct_zero]
  have u := (Submodule.finrank_mono sub).trans (row_ceiling _)
  exact (show ∀ a b c d : ℕ, a ≤ 4*b → b < c → d+c=4 → a+4*d ≤ 12 by
    intros;omega) _ _ _ _ u (Submodule.finrank_lt_finrank_of_lt l) (ann_dim W)

end Root

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Root.room
