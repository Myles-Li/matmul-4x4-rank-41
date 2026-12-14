import LinkWeak

/-! # Physical pairs and fourteen independent central inputs -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t} (m : Model d)


namespace Model

def observe : Target →ₗ[ℂ] Mat4 × Mat4 :=
  (-(m.assemble (m.theta d.j))).prod (m.assemble (m.theta d.f))

def readout := m.observe.comp m.response

def physical := m.weak.map m.readout

theorem blocks_scale (M : Mat4) (T : Tensor 40) (c : ℂ) :
    blocks r.F M (c • T) = c • blocks r.F M T := by
  ext i j
  exact congrFun (decode_smul r.F M (T (Seven.axis i)) c) j

theorem readout_at (x : X) (M : firstSlot r) :
    m.readout (simple x M) =
      (blocks r.F M.val (m.p (m.left x)),blocks r.F M.val (m.p (m.right x))) := by
  apply Prod.ext
  · change -(m.assemble (m.theta d.j) (m.response (simple x M))) = _
    rw [m.assemble_simple,m.link_j,LinearMap.neg_apply,← neg_one_smul ℂ (m.left x),
      map_smul,blocks_scale,neg_one_smul,neg_neg]
  change m.assemble (m.theta d.f) (m.response (simple x M)) = _
  rw [m.assemble_simple,m.link_f]

theorem central_zero (M : firstSlot r) : m.readout (simple m.z M) = 0 := by
  have h : blocks r.F M.val 0 = 0 := by
    ext i j
    exact congrFun (map_zero (readAt r.F M.val)) j
  rw [m.readout_at,m.zeroL,m.zeroR,h];rfl

theorem independent : Function.Injective (m.evaluation.comp (simple m.z)) := by
  intro M N k
  apply Subtype.ext
  apply Matrix.vecMul_injective
  funext u
  apply m.free
  funext j
  change coord j (m.B (vecMul u M.val) m.z) = coord j (m.B (vecMul u N.val) m.z)
  rw [← m.pairing,← m.pairing]
  exact congrArg (dotLeft u) (LinearMap.congr_fun k (coord j))

end Model

end Rank41.Ten

#print axioms Rank41.Ten.Model.readout_at
#print axioms Rank41.Ten.Model.central_zero
#print axioms Rank41.Ten.Model.independent
