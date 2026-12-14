import TwvExact

/-! # Identifying the tensors that vanish at the radial point -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


open Rank41.Slc

theorem stack_outer (T : Tensor n) (x c : V) :
    stack (vecMulVec x c) T = (T c).1 x := by
  have h := congrArg (fun a => (T a).1 x) (coord_sum c)
  simp only [map_sum,map_smul,Prod.fst_sum,Prod.smul_fst,LinearMap.sum_apply,
    LinearMap.smul_apply] at h
  simp only [stack,outer_apply,dotProduct_single,mul_one,map_smul]
  exact h

theorem blocks_row (F : Square ℂ (Fin n)) (M : Mat4) (T : Tensor n) (c : V) :
    vecMul c (blocks F M T) = decodeRow F M (T c) := by
  have h := congrArg ((readAt F M).comp T) (coord_sum c)
  rw [map_sum] at h
  simp only [map_smul,LinearMap.comp_apply,readAt_eq] at h
  rw [← h]
  funext j
  simp [vecMul,blocks,dotProduct,Finset.sum_apply]

theorem pair_witness {T : Tensor n} (l : Compatible r.F r.i r.j T) (z : T r.y = 0) :
    send r.F r.X (blocks r.F r.P T) = send r.F r.P (blocks r.F r.X T) := by
  obtain ⟨w,h⟩ := l.2.2
  have x := h _ (X_open r)
  have p := h _ (P_open r)
  unfold X at x
  unfold P at p
  rw [stack_outer,z] at x p
  simp at x p
  exact swap (X_open r) (P_open r) (w := w) x p

namespace Frame
variable (t : Frame r)

theorem exact_field (two : r.I.card = 2) {T : Tensor n}
    (l : Compatible r.F r.i r.j T) (z : T r.y = 0) : ∃ u, t.field u = T := by
  have w := pair_witness l z
  let u : r.pairSpace := ⟨blocks r.F r.X T,(r.pair_mem _).mpr ⟨_,w⟩⟩
  have h : r.mate u = blocks r.F r.P T := r.xinj ((r.mate_eq u).trans w.symm)
  refine ⟨u,LinearMap.ext ?_⟩
  intro c
  have e := l.switch c r.y
  rw [z,map_zero] at e
  obtain ⟨v,hv⟩ := t.exact_base two (l.1 c) e
  rw [t.field_eq,← hv]
  congr 1
  apply t.row_inj
  apply Prod.ext
  · change t.R r.X _ = t.R r.X _
    rw [t.first,t.row,← t.core_y r.x,← t.base_decode,hv]
    exact blocks_row _ _ _ _
  · change t.R r.P _ = t.R r.P _
    rw [t.second,t.other,h,← t.core_y r.p,← t.base_decode,hv,blocks_row]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.exact_field
