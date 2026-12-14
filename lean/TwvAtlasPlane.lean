import TwvAtlasRank

/-! # A two-dimensional image on the seed plane -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Atlas
variable (b : Atlas r)

theorem high (a d : ℂ) (ha : a ≠ 0 ∨ d ≠ 0) : 3 ≤ (b.col a d).rank := by
  let K := LinearMap.ker (b.col a d).mulVecLin
  let H := (b.tensor.flip r.y).domRestrict K
  have inj : Function.Injective H := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    have f : (b.P x.val).2 = 0 := (b.tensor_y x.val).symm.trans h
    have z : b.seed (b.P x.val).1 = x.val := b.P.injective
      ((b.projection _).trans (Prod.ext rfl f.symm))
    have j := b.seed_detect a d ha (b.P x.val).1 (by rw [z]; exact x.property)
    exact Subtype.ext (b.P.injective ((Prod.ext j f).trans (map_zero _).symm))
  have l : LinearMap.range H ≤ LinearMap.ker (axis a d) := by
    rintro _ ⟨v,rfl⟩
    change axis a d (b.tensor v.val r.y) = 0
    rw [← b.col_eq,show b.col a d *ᵥ v.val = 0 from v.property,dotProduct_zero]
  have le := (Submodule.finrank_mono l).trans (axis_small ha)
  rw [LinearMap.finrank_range_of_inj inj] at le
  have k := ker_dim (b.col a d)
  have q := Nat.add_le_add_left le (b.col a d).rank
  have h : 4 ≤ (b.col a d).rank + 1 := Eq.trans_le k.symm q
  omega

def planeMap (a d : ℂ) := (b.col a d).mulVecLin.comp b.seed

theorem plane_inj (a d : ℂ) (ne : a ≠ 0 ∨ d ≠ 0) :
    Function.Injective (b.planeMap a d) :=
  (injective_iff_map_eq_zero _).mpr (b.seed_detect a d ne)

theorem plane_range (a d : ℂ) (ne : a ≠ 0 ∨ d ≠ 0) {c : V} (hc : FreeRow r.y c)
    (k : ∀ u, axis a d (b.toBand.action c u) = 0) :
    LinearMap.range (b.planeMap a d) = perp r.y ⊓ perp c := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨u,rfl⟩
    change r.y ⬝ᵥ (b.col a d *ᵥ b.seed u) = 0 ∧ c ⬝ᵥ (b.col a d *ᵥ b.seed u) = 0
    rw [b.col_eq,b.col_eq,b.seed_eq,b.seed_eq,b.toBand.action_y,map_zero,k]
    exact ⟨rfl,rfl⟩
  rw [double_perp r.y r.g.toFrame.right_ne hc,
    LinearMap.finrank_range_of_inj (b.plane_inj _ _ ne),dim_two]

end Atlas

end Rank41.Twv

#print axioms Rank41.Twv.Atlas.high
#print axioms Rank41.Twv.Atlas.plane_range
