import TwvWeights

/-! # The polarized image and its membership condition -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Basis
variable (b : Basis r)

theorem tile_read (M N : Mat4) (x v : V) :
    tile b.C b.D M (b.rows N) x *ᵥ v =
      (M * b.toFrame.applyT (b.p v) (b.toFrame.R N)) *ᵥ x := by
  rw [tile_eq,hit_eq,add_mulVec,smul_mulVec,smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,
    b.apply_coords,Matrix.mul_add,mul_vecMulVec,mul_vecMulVec,
    add_mulVec,outer_apply,outer_apply,dotProduct_comm x,dotProduct_comm x]
  rfl

theorem recover_eq {M N : Mat4} (h : M ∈ firstSlot r) (k : N ∈ firstSlot r) :
    b.recoverAll (doubled r N M) =
      tile b.C b.D M (b.rows N) + tile b.C b.D N (b.rows M) := by
  apply LinearMap.ext
  intro x
  apply Matrix.mulVec_injective
  funext v
  change assemble (b.recoverAt (doubled r N M)) x *ᵥ v =
    (tile b.C b.D M (b.rows N) x + tile b.C b.D N (b.rows M) x) *ᵥ v
  rw [assemble_eq,add_mulVec,b.tile_read,b.tile_read,← add_mulVec,
    ← b.toFrame.squares b.zeroCorrection (first_iff.mp h).1 (first_iff.mp h).2
      (first_iff.mp k).1 (first_iff.mp k).2]
  simp only [recoverAt,LinearMap.comp_apply,doubled_eq]
  rfl

def recoverSlot := b.recoverAll.domRestrict (supportedOff r.I)

theorem packed : Packed (firstSlot r) b.C b.D b.rows (LinearMap.range b.recoverSlot) :=
  fun M h N k => ⟨⟨_,doubled_mem r M N⟩,b.recover_eq h k⟩

theorem zero_doubled {M N : Mat4} (m : M ∈ b.W) (n' : N ∈ b.W) :
    b.recoverAll (doubled r N M) = 0 := by
  rw [b.recover_eq (b.W_mem.mp m).1 (b.W_mem.mp n').1,
    (b.rows_zero _).2 (b.W_mem.mp m).2,(b.rows_zero _).2 (b.W_mem.mp n').2]
  apply LinearMap.ext
  intro x
  simp [tile_eq]

end Basis

end Rank41.Twv

#print axioms Rank41.Twv.Basis.packed
#print axioms Rank41.Twv.Basis.zero_doubled
