import QuintCouples

/-! # The annihilator of the weighted readings in the active space -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


abbrev relations (r : Radial 40) := LinearMap.range (physical r)

def dualRows (r : Radial 40) : Words 40 →ₗ[ℂ] relations r →ₗ[ℂ] ℂ :=
  ((relations r).subtype.lcomp ℂ ℂ).comp (dotProductBilin ℂ ℂ)

abbrev invisible (r : Radial 40) := supportedOff r.I ⊓ LinearMap.ker (dualRows r)

theorem relations_off : relations r ≤ supportedOff r.I := by
  rintro _ ⟨x,rfl⟩
  exact physical_off x

theorem dual_onto (r : Radial 40) :
    (supportedOff r.I).map (dualRows r) = ⊤ := by
  classical
  obtain ⟨p,h⟩ := (relations r).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (relations r).subtype_injective)
  apply top_unique
  intro f _
  let g := f.comp p
  let w : Words 40 := fun i => if i ∈ r.I then 0 else g (Pi.single i 1)
  refine ⟨w,(Rank41.off_iff _ _).mpr (fun i m => by simp only [w,if_pos m]),?_⟩
  apply LinearMap.ext
  intro x
  change w ⬝ᵥ x.val = f x
  have y : ∑ i, x.val i • (Pi.single i 1 : Words 40) = x.val := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have e : w ⬝ᵥ x.val = g x.val := by
    conv_rhs => rw [← y,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm]
    by_cases l : i ∈ r.I
    · rw [(Rank41.off_iff _ _).mp (relations_off x.property) i l,zero_mul,zero_mul]
    simp only [w,if_neg l]
  rw [e,show g x.val = f (p x.val) from rfl,show p x.val = x from LinearMap.congr_fun h x]

theorem orthogonal (a : r.Covered) {C : Mat4} (c : C ∈ r.firstPanel)
    (x : Domain r) (B : Mat4) :
    weighted r C x ⬝ᵥ r.scale r.P (rightData r B) =
    weighted r (r.nextTest C) x ⬝ᵥ rightData r B ∧
    weighted r C x ⬝ᵥ r.scale r.X (rightData r B) = weighted r C x ⬝ᵥ rightData r B := by
  constructor <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    simp only [weighted_eq,scale_apply] <;> by_cases m : i ∈ r.I
  · rw [(Rank41.off_iff _ _).mp (shifted_off a x) i m];ring
  · unfold weight
    rw [r.test_ratio c m,ratio];ring
  · rw [(Rank41.off_iff _ _).mp (shifted_off a x) i m];ring
  rw [div_self (r.active_nonzero _ m),one_mul]

namespace Case
variable (a : Case r s)
include a

theorem invisible_dim : finrank ℂ (invisible r) ≤ 26 := by
  have k := Twv.balance (supportedOff r.I) (dualRows r)
  rw [dual_onto,finrank_top,finrank_linearMap,finrank_self,mul_one] at k
  have h := dim_off r.I
  rw [a.chosen.two,Fintype.card_fin] at h
  have i := a.twelve
  change finrank ℂ (relations r) + finrank ℂ (invisible r) = _ at k
  have z : finrank ℂ (supportedOff r.I) = 38 := Nat.add_left_cancel (n := 2) h
  rw [z] at k
  change 12 ≤ finrank ℂ (relations r) at i
  omega

theorem upper {C : Mat4} (m : C ∈ r.secondPanel) :
    LinearMap.range (weighted r C) ≤ invisible r := by
  rintro _ ⟨x,rfl⟩
  constructor
  · apply (Rank41.off_iff _ _).mpr
    intro i h
    rw [weighted_eq,(Rank41.off_iff _ _).mp (shifted_off a.front.cov x) i h,mul_zero]
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  rintro ⟨_,B,rfl⟩
  change weighted r C x ⬝ᵥ
    (r.scale r.P (rightData r B.1.val) - r.scale r.X (rightData r B.2.val)) = 0
  rw [dotProduct_sub,(orthogonal a.front.cov m.1 x _).1,(orthogonal a.front.cov m.1 x _).2,
    a.perpendicular m.2 x B.1.property,a.perpendicular m.1 x B.2.property,sub_zero]

end Case

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.invisible_dim
#print axioms Rank41.Radial.Quint.Case.upper
