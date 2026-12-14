import PolesFew

/-! # Intersections of two six-dimensional images on a common plane -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil Restriction Rank41.Cauchy
variable {b : V} {B C : r.pairSpace}

def joint (r : Radial n) (b : V) (B C : r.pairSpace) : Submodule ℂ (Words n) :=
  LinearMap.range (r.shot b B) ⊔ LinearMap.range (r.shot b C)

structure Double (r : Radial n) (b : V) (B C : r.pairSpace) : Prop where
  left : Contact r b B
  right : Contact r b C
  all : ∀ i, r.F.right i B.val = 0 → r.F.right i C.val = 0
  inj : ∀ t : ℂ, Function.Injective (r.shot b C - t • r.shot b B)

namespace Double
variable (d : Double r b B C)
include d

theorem bound : joint r b B C ≤ r.thin b := by
  apply sup_le
  · rintro _ ⟨x,rfl⟩
    exact d.left.thin x
  · rintro _ ⟨x,rfl⟩
    exact d.right.thin x

def ratios (r : Radial n) (B C : r.pairSpace) : Words n :=
  fun i => r.F.right i C.val / r.F.right i B.val

theorem shift (x : T) : ratios r B C * r.shot b B x = r.shot b C x := by
  funext i
  rw [Pi.mul_apply,shot_apply,shot_apply,send_apply,send_apply]
  by_cases h : r.F.right i B.val = 0
  · rw [h,d.all i h]; simp
  rw [mul_left_comm,show ratios r B C i * r.F.right i B.val = r.F.right i C.val from
    div_mul_cancel₀ _ h]

theorem free : Free (LinearMap.mulLeft ℂ (ratios r B C)) (LinearMap.range (r.shot b B)) := by
  rintro c _ ⟨x,rfl⟩ e
  have eq : (r.shot b C - c • r.shot b B) x = 0 := sub_eq_zero.mpr ((d.shift x).symm.trans e)
  rw [d.inj c (eq.trans (map_zero _).symm),map_zero]

theorem many (l : LinearIndependent ℂ (squares r b)) :
    7 ≤ finrank ℂ (joint r b B C) ∧
    (finrank ℂ (joint r b B C) ≤ 7 → 10 ≤ (missed r B).card) := by
  let U := LinearMap.range (r.shot b B)
  let D := LinearMap.mulLeft ℂ (ratios r B C)
  have k : U ⊔ U.map D ≤ joint r b B C := by
    apply sup_le le_sup_left
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact Submodule.mem_sup_right ⟨x,(d.shift x).symm⟩
  have j := Submodule.finrank_mono k
  have six : finrank ℂ U = 6 := (LinearMap.finrank_range_of_inj d.left.inj).trans dimT
  have g := d.free.growth (show 0 < finrank ℂ U by omega)
  change finrank ℂ U < finrank ℂ ↥(U ⊔ U.map D) at g
  exact ⟨by omega,
    fun h => lost_labels d.left l (short_products six d.free (j.trans h))⟩

end Double

end Rank41.Poles

#print axioms Rank41.Poles.Double.many

