import PolesCutoff

/-! # A jump in the kernel contradicts a first variation -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil
variable {b : V} {B C u : r.pairSpace}

theorem match_all
    (s : ∀ i, r.F.right i B.val = 0 → i ∉ r.I → r.F.right i = 0)
    {x y p q : T} (m : r.shot b B x = r.shot b C y) (l : r.shot b B p = r.shot b C q)
    (v : r.pairSpace) :
    r.decode (r.panel b x) (r.shot b v q) = r.decode (r.panel b p) (r.shot b v y) := by
  apply congrArg (out r.F)
  funext k
  by_cases hi : k ∈ r.I
  · rw [scale_apply,scale_apply,r.silent _ hi,div_zero,div_zero,zero_mul,zero_mul]
  have a := congrFun m k
  have d := congrFun l k
  simp only [shot_apply,send_apply] at a d
  have h := match_scalar a d (w := r.F.right k v.val) (fun w => by rw [s k w hi]; rfl)
  simp only [shot_apply,scale_apply,send_apply,div_eq_mul_inv]
  calc
    _ = r.F.left k (r.panel b x) * r.F.left k (r.panel b q) * r.F.right k v.val *
        (r.F.left k r.X)⁻¹ := by ring
    _ = _ := by rw [h]; ring

theorem no_double (size : n ≤ 40) {z : V} (sharp : Sharp r.F z)
    (yz : r.y ⬝ᵥ z = 0) (bz : b ⬝ᵥ z = 0)
    (sm : finrank ℂ r.simult = 12) (p : Contact r b u) (t : ∀ c, ∃ v, r.slice b v + r.slice c u = 0)
    (d : Double r b B C) : False := by
  have high := d.full size sharp yz bz (p.all_independent sm t)
  have law : CrossLaw (r.shot b B) (r.shot b C) := by
    intro x y p₁ q m l i
    apply p.injective
    rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul]
    apply Matrix.vecMul_injective
    funext c
    obtain ⟨v,e⟩ := t c
    have a := match_all high m l v
    rw [decoded_move p.cov p.physical (p.shift sm c e),
      decoded_move p.cov p.physical (p.shift sm c e),neg_inj] at a
    dsimp only
    rw [vecMul_add,vecMul_add,vecMul_smul,vecMul_smul,vecMul_smul,vecMul_smul]
    funext j
    exact congrArg (fun M : Mat4 => M i j) a
  have low := matched _ _ d.left.inj d.inj (by
    intro x y p₁ q m l i
    rw [add_comm,add_comm (coord i p₁ • y)]
    exact law q p₁ y x l.symm m.symm i)
  rw [sup_comm] at low
  have k := (Submodule.finrank_mono d.bound).trans (r.dim_thin p.free).le
  exact (show ¬ 11 ≤ 8 by decide) (low.trans k)

end Rank41.Poles

#print axioms Rank41.Poles.no_double
