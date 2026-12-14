import SevenApart

/-! # Blocks supported on a plane and their active evaluations -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y}

namespace Presentation
variable (p : Presentation r m)

def block (B : End ℂ V) : Mat4 →ₗ[ℂ] Mat4 where
  toFun M := blocks r.F M (p.s.comp B)
  map_add' M N := by
    ext i j
    have a := map_add (decodeAt r (p.s (B (axis i)))) M N
    rw [decodeAt_eq,decodeAt_eq,decodeAt_eq] at a
    exact congrFun a j
  map_smul' c M := by
    ext i j
    have a := map_smul (decodeAt r (p.s (B (axis i)))) c M
    rw [decodeAt_eq,decodeAt_eq] at a
    exact congrFun a j

theorem block_row (B : End ℂ V) (M : Mat4) (c : V) :
    vecMul c (p.block B M) = decodeRow r.F M (p.s (B c)) :=
  blocks_row _ _ _ _

theorem block_columns {B : End ℂ V} (h : B ∈ C) (M : Mat4) :
    p.block B M ∈ columnsIn (LinearMap.range B) := by
  intro x
  rw [← ann_ann (LinearMap.range B)]
  apply ann_iff.mpr
  intro a m0
  have l : B a = 0 := support_sym (m.net.sym _ h) le_rfl m0
  rw [dotProduct_comm,dotProduct_mulVec,p.block_row,l,map_zero,
    ← readAt_eq,map_zero,zero_dotProduct]

theorem simple {M : firstSlot r} {x : X} (k : ∀ a, M.val *ᵥ m.p x a = 0) :
    Twv.diag r.F M.val (p.u x) = ev r.F r.i r.j (p.block (m.p x) M.val) := by
  rw [p.carries _ _ (first_iff.mp M.property)]
  suffices h : stack M.val (p.s.comp (m.p x)) = 0 by rw [h,add_zero];rfl
  have su : Function.Surjective m.represent :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_linearMap,finrank_self,mul_one])).mp m.represent_inj
  obtain ⟨l,rfl⟩ := su x
  change stack M.val (p.s.comp (m.p (m.representative l m.z))) = 0
  rw [← p.remainder_atom l M m.z,p.remainder_at]
  apply Finset.sum_eq_zero
  intro i _
  have e : m.evaluation (firstSlot r) (l.smulRight M) (m.action.op i m.z) = 0 :=
    (m.eval_atom_at l M m.z (axis i)).trans (k _)
  rw [e,map_zero]

end Presentation

end Rank41.Seven

#print axioms Rank41.Seven.Presentation.block_columns
#print axioms Rank41.Seven.Presentation.simple
