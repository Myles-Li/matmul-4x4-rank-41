import ShotCapacity

/-! # A nonzero multiplier cannot remain physical on a moving plane -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


structure Moving (b : V) : Prop where
  good : ∃ z, r.y ⬝ᵥ z = 0 ∧ b ⬝ᵥ z ≠ 0
  mob : r.Mobile b
  inj : r.goodShots b

theorem no_physical (g : r.Covered) (small : finrank ℂ r.simult ≤ 14)
    {b : V} (p : r.Moving b) (dim : 2 ≤ finrank ℂ (r.onPlane b))
    {B : r.pairSpace} (hb : B ∈ r.onPlane b) (nb : B ≠ 0) : r.family b B ≠ 0 := by
  intro e
  obtain ⟨W,hw,ne⟩ : ∃ W ∈ r.onPlane b, W ∉ Submodule.span ℂ {B} := by
    by_contra! bad
    have s : r.onPlane b ≤ Submodule.span ℂ {B} := fun x hx => bad x hx
    have c := Submodule.finrank_mono s
    rw [finrank_span_singleton nb] at c
    omega
  have nw : W ≠ 0 := by rintro rfl; exact ne (Submodule.zero_mem _)
  have inj := p.inj W hw nw
  have ip := p.inj B hb nb
  have ub := r.shot_bound g small p.good hb hw inj ip e
  apply Nat.not_le_of_lt (Nat.lt_succ_of_le ub)
  refine matched _ _ inj ?_ (law_of_motion g p.mob e ip W)
  intro c
  have ne' : B - c • W ≠ 0 := by
    intro eq
    have z := sub_eq_zero.mp eq
    have nc : c ≠ 0 := by rintro rfl; exact nb (z.trans (zero_smul _ _))
    exact ne (Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [z,inv_smul_smul₀ nc]⟩)
  have t := p.inj _ ((r.onPlane b).sub_mem hb ((r.onPlane b).smul_mem c hw)) ne'
  have eq : r.shot b (B - c • W) = r.shot b B - c • r.shot b W := by
    apply LinearMap.ext
    intro u
    change send r.F (r.panel b u) (B.val - c • W.val) =
      send r.F (r.panel b u) B.val - c • send r.F (r.panel b u) W.val
    rw [map_sub,map_smul]
  exact eq ▸ t

end Rank41.Radial

#print axioms Rank41.Radial.no_physical
