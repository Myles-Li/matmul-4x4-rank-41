import TwvAtlas

/-! # Minimum rank of every nonzero row direction -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


def axis (a d : ℂ) : Two →ₗ[ℂ] ℂ := a • LinearMap.fst ℂ ℂ ℂ + d • LinearMap.snd ℂ ℂ ℂ

theorem axis_eq (a d : ℂ) (x : Two) : axis a d x = a * x.1 + d * x.2 := rfl

theorem dim_two : finrank ℂ Two = 2 := by simp [Two,finrank_prod]

theorem axis_small {a d : ℂ} (h : a ≠ 0 ∨ d ≠ 0) :
    finrank ℂ (LinearMap.ker (axis a d)) ≤ 1 := by
  have ne : LinearMap.range (axis a d) ≠ ⊥ := by
    intro e
    have zero (x : Two) : axis a d x = 0 := by
      have z : axis a d x ∈ LinearMap.range (axis a d) := ⟨x,rfl⟩
      rwa [e,Submodule.mem_bot] at z
    rcases h with h|h
    · exact h (by simpa [axis_eq] using zero (1,0))
    · exact h (by simpa [axis_eq] using zero (0,1))
  have p : 0 < finrank ℂ (LinearMap.range (axis a d)) := finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr ne)
  have l := (axis a d).finrank_range_add_finrank_ker
  rw [dim_two] at l
  omega

namespace Atlas
variable (b : Atlas r)

theorem onto {x : Two} (hx : x ≠ 0) :
    Function.Surjective (b.toBand.action.flip x) := by
  have ne : b.J x ≠ 0 := fun e => hx (b.inj (e.trans (map_zero _).symm))
  have l : rk (r.pairedGrid (b.J x)) ≤ rk (b.toBand.action.flip x) := by
    apply rk_mono
    intro c h
    change b.toBand.action c x = 0 at h
    change r.slice c (b.J x) = 0
    rw [← b.toFrame.read,← b.toBand.action_eq,h,map_zero,map_zero]
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top,dim_two]
  exact (grid_rank b.no ne).trans l

def col (a d : ℂ) := a • b.C + d • b.D

theorem col_eq (a d : ℂ) (c v : V) :
    c ⬝ᵥ (b.col a d *ᵥ v) = axis a d (b.tensor v c) := by
  rw [col,add_mulVec,smul_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,
    dotProduct_smul,b.coord,axis_eq]
  rfl

theorem seed_detect (a d : ℂ) (ha : a ≠ 0 ∨ d ≠ 0) (x : Two)
    (hv : b.col a d *ᵥ b.seed x = 0) : x = 0 := by
  by_contra hx
  have top : LinearMap.ker (axis a d) = ⊤ := by
    apply top_unique
    intro w _
    obtain ⟨c,hc⟩ := b.onto hx w
    rw [LinearMap.mem_ker,← hc,LinearMap.flip_apply,← b.seed_eq,← b.col_eq,
      hv,dotProduct_zero]
  have l := axis_small ha
  rw [top,finrank_top,dim_two] at l
  contradiction

end Atlas

end Rank41.Twv

#print axioms Rank41.Twv.axis_small
#print axioms Rank41.Twv.Atlas.onto
#print axioms Rank41.Twv.Atlas.seed_detect
