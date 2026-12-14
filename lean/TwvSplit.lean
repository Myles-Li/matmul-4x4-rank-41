import TwvBind
import TwvTwo

/-! # Two-row compatible tensors -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


def rowTerm (z : V) (s : Datum n) : Tensor n := (dotLeft z).smulRight s

theorem rowTerm_eq (z : V) (s : Datum n) (c : V) :
    rowTerm z s c = (c ⬝ᵥ z) • s := by
  rw [dotProduct_comm]
  rfl

theorem stack_term (z : V) (s : Datum n) (M : Mat4) :
    stack M (rowTerm z s) = s.1 (M *ᵥ z) := by
  have e := congrArg (s.1.comp (M.mulVecLin)) (coord_sum z)
  rw [map_sum] at e
  simp only [map_smul,LinearMap.comp_apply,mulVecLin_apply] at e
  simp only [stack,rowTerm_eq,single_dotProduct,one_mul,Prod.smul_fst,
    LinearMap.smul_apply]
  exact e

theorem blocks_term (F : Square ℂ (Fin n)) (z : V) (s : Datum n) (M : Mat4) :
    blocks F M (rowTerm z s) = vecMulVec z (decodeRow F M s) := by
  ext k j
  change decodeRow F M (rowTerm z s (Pi.single k 1)) j = z k * _
  rw [rowTerm_eq,single_dotProduct,one_mul,decode_smul]
  rfl

theorem stack_add (M : Mat4) (T U : Tensor n) : stack M (T + U) = stack M T + stack M U := by
  simp only [stack,LinearMap.add_apply,Prod.fst_add,Finset.sum_add_distrib]

theorem pair_identity {F : Square ℂ (Fin n)} {i j : Fin n} {z w : V}
    {s t : Datum n} {u : Words n} (a : Carries F i j (rowTerm z s + rowTerm w t) u)
    {M : Mat4} (h : OpenSlot F i j M) :
    diag F M u = ev F i j (vecMulVec z (decodeRow F M s) + vecMulVec w (decodeRow F M t)) +
      (s.1 (M *ᵥ z) + t.1 (M *ᵥ w)) := by
  rw [a M h,block_add,blocks_term,blocks_term,stack_add,stack_term,stack_term]

theorem raw_ev {F : Square ℂ (Fin n)} {i j : Fin n} (h : Correct F)
    {M : Mat4} (o : OpenSlot F i j M) (B : Mat4) : raw F M (ev F i j B) = M * B := by
  change out F (diag F M (Slc.record F i j B)) = _
  rw [Slc.diag_record o,recover F h]

end Rank41.Twv

#print axioms Rank41.Twv.stack_term
#print axioms Rank41.Twv.blocks_term
#print axioms Rank41.Twv.pair_identity
#print axioms Rank41.Twv.raw_ev
