import PhysicalLift

/-! # Quadratic relations on the visible coordinates -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


theorem match_scalar {a b c d u v w : ℂ} (p : a*u = b*v) (q : c*u = d*v)
    (support : u = 0 → w = 0) : a*d*w = c*b*w := by
  by_cases nu : u = 0
  · rw [support nu,mul_zero,mul_zero]
  apply mul_right_cancel₀ nu
  calc
    _ = a*u*d*w := by ring
    _ = c*u*b*w := by rw [p,q]; ring
    _ = _ := by ring

variable {r} {b : V} {B C W : r.pairSpace}

theorem match_decode (s : ∀ k, r.F.right k B.val = 0 → r.F.right k C.val = 0)
    {p q u v : T} (m : r.shot b B p = r.shot b W q) (l : r.shot b B u = r.shot b W v) :
    r.decode (r.panel b p) (r.shot b C v) = r.decode (r.panel b u) (r.shot b C q) := by
  apply congrArg (out r.F)
  funext k
  have a := congrFun m k
  have d := congrFun l k
  simp only [shot_apply,send_apply] at a d
  have h := match_scalar a d (s k)
  simp only [shot_apply,scale_apply,send_apply,div_eq_mul_inv]
  calc
    _ = r.F.left k (r.panel b p) * r.F.left k (r.panel b v) * r.F.right k C.val *
        (r.F.left k r.X)⁻¹ := by ring
    _ = _ := by rw [h]; ring

theorem law_of_motion (g : r.Covered) (bq : r.Mobile b) (h : r.family b B = 0)
    (inj : Function.Injective (r.shot b B)) (W : r.pairSpace) :
    CrossLaw (r.shot b B) (r.shot b W) := by
  intro p q u v m l i
  have ip : Function.Injective (r.physical b B) := by
    intro x y e
    apply inj
    rw [← (physical_at h x).2,← (physical_at h y).2,e]
  apply ip
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  apply Matrix.vecMul_injective
  funext c
  obtain ⟨C,s,k⟩ := bq B h c
  have a := match_decode s m l
  rw [decoded_move g h k,decoded_move g h k,neg_inj] at a
  dsimp only
  rw [vecMul_add,vecMul_add,vecMul_smul,vecMul_smul,vecMul_smul,vecMul_smul]
  funext j
  have t := congrArg (fun M : Mat4 => M i j) a
  exact t

end Rank41.Radial

#print axioms Rank41.Radial.law_of_motion
