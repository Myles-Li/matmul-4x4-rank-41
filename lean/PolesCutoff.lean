import PolesJoint

/-! # A common column detects every active loss on a joint image -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil Restriction
variable {b : V} {B C : r.pairSpace}

namespace Double
variable (d : Double r b B C)
include d

theorem quiet (w : Words n) (m : w ∈ joint r b B C) (i : Fin n)
    (hi : i ∈ missed r B) : w i = 0 := by
  have j := (missed_iff.mp hi).1
  obtain ⟨_,⟨x,rfl⟩,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp m
  rw [Pi.add_apply,shot_apply,shot_apply,send_apply,send_apply,j,d.all i j,
    mul_zero,mul_zero,add_zero]

theorem cutoff {z : V} (yz : r.y ⬝ᵥ z = 0) (bz : b ⬝ᵥ z = 0) :
    rk (Cub.reads r.F (missed r B) z) + finrank ℂ (joint r b B C) ≤ 8 := by
  let V₀ := r.thin b
  let s := missed r B
  let L := (coordinateMap s).domRestrict V₀
  have small : joint r b B C ≤ (LinearMap.ker L).map V₀.subtype := by
    intro w m
    exact ⟨⟨_,d.bound m⟩,LinearMap.mem_ker.mpr (funext fun i => d.quiet _ m i i.property),rfl⟩
  have a := Submodule.finrank_mono small
  rw [Submodule.finrank_map_subtype_eq] at a
  let J := (send r.F r.X).comp (rowOuter z)
  have land (v : V) : J v ∈ V₀ := by
    refine ⟨⟨vecMulVec z v,by change vecMul r.y (vecMulVec z v) = 0; rw [vecMul_vecMulVec,yz,zero_smul],rfl⟩,?_⟩
    change vecMul b (r.splitWord (send r.F r.X (vecMulVec z v))) = 0
    rw [r.splitWord_eq,vecMul_vecMulVec,bz,zero_smul]
  have low : rk (Cub.reads r.F s z) ≤ rk L := by
    apply le_trans _ (Submodule.finrank_mono (LinearMap.range_comp_le_range (J.codRestrict V₀ land) L))
    apply rk_mono
    intro x hx
    apply test_zero.mpr
    intro i hi
    have h : r.F.left i r.X * r.F.right i (vecMulVec z x) = 0 := congrFun hx ⟨i,hi⟩
    exact (mul_eq_zero.mp h).resolve_left (r.active_nonzero i (missed_iff.mp hi).2)
  have dim : rk L + finrank ℂ (LinearMap.ker L) = 8 :=
    L.finrank_range_add_finrank_ker.trans (r.dim_thin d.left.free)
  exact (Nat.add_le_add low a).trans dim.le

theorem full (size : n ≤ 40) {z : V} (p : Sharp r.F z) (yz : r.y ⬝ᵥ z = 0)
    (bz : b ⬝ᵥ z = 0) (l : LinearIndependent ℂ (squares r b)) :
    ∀ i, r.F.right i B.val = 0 → i ∉ r.I → r.F.right i = 0 := by
  have k := d.cutoff yz bz
  obtain ⟨lo,h⟩ := d.many l
  have a := column_few r.correct size p
    (show rk (Cub.reads r.F (missed r B) z) ≤ 1 by omega)
  have e : Cub.reads r.F (missed r B) z = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp
      (show rk (Cub.reads r.F (missed r B) z) = 0 by omega))
  intro i hi j
  exact p.sees (fun x => test_zero.mp (LinearMap.congr_fun e x) i (missed_iff.mpr ⟨hi,j⟩))

end Double

end Rank41.Poles

#print axioms Rank41.Poles.Double.cutoff
#print axioms Rank41.Poles.Double.full

