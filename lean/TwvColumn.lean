import TwvBasis
import TwvPanel

/-! # Minimum rank of the auxiliary pencil -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Basis
variable (b : Basis r)
include b

theorem dim_pair : finrank ℂ r.pairSpace = 2 := by
  rw [b.u.finrank_eq]
  simp [Two,finrank_prod]

theorem local_onto {u : r.pairSpace} (hu : u ≠ 0) :
    Function.Surjective (b.toFrame.A.flip u) := by
  have l : rk (r.pairedGrid u) ≤ rk (b.toFrame.A.flip u) := by
    apply rk_mono
    intro c h
    change b.toFrame.A c u = 0 at h
    change r.slice c u = 0
    rw [← b.toFrame.read c u,h,map_zero]
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top,b.dim_pair]
  exact (grid_rank b.no hu).trans l

theorem func_kernel {a d : ℂ} (ha : a ≠ 0 ∨ d ≠ 0) :
    finrank ℂ (LinearMap.ker (b.func a d)) ≤ 1 := by
  have ne : LinearMap.range (b.func a d) ≠ ⊥ := by
    intro e
    have zero (x y : ℂ) : a * x + d * y = 0 := by
      obtain ⟨u,hu⟩ := b.u.surjective (x,y)
      have h : b.func a d u ∈ LinearMap.range (b.func a d) := ⟨u,rfl⟩
      rw [e,Submodule.mem_bot] at h
      change a * (b.u u).1 + d * (b.u u).2 = 0 at h
      rwa [hu] at h
    rcases ha with h | h
    · exact h (by simpa using zero 1 0)
    · exact h (by simpa using zero 0 1)

  have pos : 0 < rk (b.func a d) := finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr ne)
  unfold rk at pos
  have k := (b.func a d).finrank_range_add_finrank_ker
  rw [b.dim_pair] at k
  omega

theorem seed_detect (a d : ℂ) (ha : a ≠ 0 ∨ d ≠ 0) (v : V)
    (hv : b.col a d *ᵥ v = 0) (zero : b.toFrame.lead (b.p v) = 0) : v = 0 := by
  have eq : b.p v ∈ LinearMap.ker b.toFrame.lead := zero
  rw [← b.toFrame.seed_range] at eq
  obtain ⟨u,hu⟩ := eq
  by_cases h : u = 0
  · exact b.p.injective (by rw [← hu,h,map_zero,map_zero])
  have top : LinearMap.ker (b.func a d) = ⊤ := by
    apply top_unique
    intro w _
    obtain ⟨c,hc⟩ := b.local_onto h w
    rw [LinearMap.mem_ker,← hc,LinearMap.flip_apply,← b.toFrame.T_seed,hu,← b.col_eq,
      hv,dotProduct_zero]
  have l := b.func_kernel ha
  rw [top,finrank_top,b.dim_pair] at l
  contradiction

theorem high (a d : ℂ) (ha : a ≠ 0 ∨ d ≠ 0) : 3 ≤ (b.col a d).rank := by
  let K := LinearMap.ker (b.col a d).mulVecLin
  let H := (b.toFrame.lead.comp b.p.toLinearMap).domRestrict K
  have inj : Function.Injective H := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    exact Subtype.ext (b.seed_detect a d ha x.val x.property h)
  have l : LinearMap.range H ≤ LinearMap.ker (b.func a d) := by
    rintro _ ⟨v,rfl⟩
    change b.func a d (b.toFrame.lead (b.p v.val)) = 0
    rw [← b.toFrame.T_y,← b.col_eq,show b.col a d *ᵥ v.val = 0 from v.property,
      dotProduct_zero]
  have le := (Submodule.finrank_mono l).trans (b.func_kernel ha)
  rw [LinearMap.finrank_range_of_inj inj] at le
  have k := ker_dim (b.col a d)
  have q := Nat.add_le_add_left le (b.col a d).rank
  have h : 4 ≤ (b.col a d).rank + 1 := Eq.trans_le k.symm q
  omega

theorem big_panel (h : Eligible (entries r.A) (entries r.N)) :
    15 ≤ finrank ℂ (panel (firstSlot r) b.C b.D) :=
  panel_lower h b.high b.sep

end Basis

end Rank41.Twv

#print axioms Rank41.Twv.Basis.high
#print axioms Rank41.Twv.Basis.big_panel
