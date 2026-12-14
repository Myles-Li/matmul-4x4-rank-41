import TwvPlainRank

/-! # The square products of tensors with zero correction -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}

namespace Frame
variable (t : Frame r)

theorem stack_plain (N M : Mat4) (l : OpenSlot r.F r.i r.j N) (T : t.blank) :
    raw r.F N (stack M T.val) = M * blocks r.F N T.val := by
  rw [stack,map_sum,← product_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(t.plain_blank T _).raw_eq l,blocks_row]

theorem word_square {T : t.blank} {w : Words 40} (h : Carries r.F r.i r.j T.val w)
    {N M : Mat4} (m : M ∈ firstSlot r) (l : N ∈ firstSlot r) :
    out r.F (filterWord (productRead r.F N M) w) =
      M * blocks r.F N T.val + N * blocks r.F M T.val := by
  rw [product_filter,h _ (first_iff.mp m),map_add,raw_ev r.correct (first_iff.mp l),
    t.stack_plain _ _ (first_iff.mp l),add_comm]

def projectionRows : Mat4 →ₗ[ℂ] V →ₗ[ℂ] t.Coords where
  toFun M := (dotProductBilin ℂ ℂ).comp ((t.coreRow M).domRestrict t.nullRows) |>.flip
  map_add' M N := by
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro u
    change t.coreRow (M+N) u.val ⬝ᵥ b = t.coreRow M u.val ⬝ᵥ b + t.coreRow N u.val ⬝ᵥ b
    rw [map_add,LinearMap.add_apply,add_dotProduct]
  map_smul' c M := by
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro u
    change t.coreRow (c • M) u.val ⬝ᵥ b = c • (t.coreRow M u.val ⬝ᵥ b)
    rw [map_smul,LinearMap.smul_apply,smul_dotProduct]

theorem projection_eq (M : Mat4) (b : V) (T : t.blank) :
    t.readColumn (t.projectionRows M b) T = blocks r.F M T.val *ᵥ b := by
  apply sub_eq_zero.mp
  apply dot_tests
  intro c
  rw [dotProduct_sub,t.column_dot,dotProduct_mulVec,blocks_row,← t.piece_base,t.base_decode]
  exact sub_self _

theorem invisible {M : Mat4} (m : M ∈ LinearMap.ker t.projectionRows)
    {u : r.pairSpace} (h : u ∈ t.nullRows) : t.coreRow M u = 0 := by
  apply dot_tests
  intro c
  rw [dotProduct_comm]
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.mem_ker.mp m) c) ⟨u,h⟩

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.word_square
#print axioms Rank41.Twv.Frame.projection_eq
