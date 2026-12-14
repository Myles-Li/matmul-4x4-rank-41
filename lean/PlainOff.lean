import PlainSize

/-! # Vanishing conditions for the two terms of a compatible tensor -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


namespace Frame
variable (t : Frame r)

local instance (t : Frame r) : AddCommGroup t.blank :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance (t : Frame r) : AddCommGroup t.nullRows :=
  Module.addCommMonoidToAddCommGroup ℂ


theorem pieces_off (T : t.blank) (M : Mat4) :
    (∀ e, M *ᵥ t.readColumn e T = 0) ↔ ∀ v : V, t.pieces T (vecMul v M) = 0 := by
  constructor
  · intro k v
    by_contra n
    obtain ⟨e,l,_⟩ := Submodule.exists_le_ker_of_notMem
      (show t.pieces T (vecMul v M) ∉ (⊥ : Submodule ℂ t.nullRows) from n)
    apply l
    rw [← t.column_dot,← dotProduct_mulVec,k,dotProduct_zero]
  intro h e
  apply dot_tests
  intro v
  rw [dotProduct_mulVec,t.column_dot,h,map_zero]

theorem blocks_off {M : Mat4} (a : M ∈ t.fixedKernel) (T : t.blank) :
    blocks r.F M T.val = 0 := by
  apply Matrix.mulVec_injective
  funext v
  rw [zero_mulVec,← t.projection_eq,LinearMap.mem_ker.mp a.2,LinearMap.zero_apply,map_zero]
  rfl

theorem stack_off {T : t.blank} {M : Mat4} (a : ∀ e, M *ᵥ t.readColumn e T = 0) :
    stack M T.val = 0 := by
  let L : Mat4 →ₗ[ℂ] Words 40 :=
    ∑ i : Fin 4, (T.val (Pi.single i 1)).1.comp (atCol (Pi.single i 1))
  have eq (A : Mat4) : L A = stack A T.val := by unfold L;rw [LinearMap.sum_apply];rfl
  have k := product_sum (1 : Mat4) M
  rw [Matrix.one_mul] at k
  rw [← eq,← k,map_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [eq,stack_outer,← t.piece_base,(t.pieces_off T M).mp a]
    simp

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.pieces_off
#print axioms Rank41.Twv.Frame.stack_off
