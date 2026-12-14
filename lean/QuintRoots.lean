import QuintEquations

/-! # The exceptional evaluations of a center -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


variable {h k : V}

abbrev Centers (r : Radial 40) (h k : V) := ↥(center r h k)

def value (r : Radial 40) (h k : V) (t : ℂ) : Centers r h k →ₗ[ℂ] V :=
  ((LinearMap.snd ℂ V V) - t • (LinearMap.fst ℂ V V)).domRestrict (center r h k)

theorem value_eq (t : ℂ) (x : Centers r h k) :
    value r h k t x = x.val.2 - t • x.val.1 := rfl

def Root (r : Radial 40) (h k : V) (t : ℂ) :=
  ∃ z : V, z ≠ 0 ∧ (z,t • z) ∈ center r h k

namespace Five
variable (a : Five r s h k)
include a

theorem active {z : V} (n : z ≠ 0) : ∃ i, a.u i ⬝ᵥ z ≠ 0 := by
  by_contra! e
  exact n (a.separates e)

theorem at_index {z : V} {t : ℂ} (m : (z,t • z) ∈ center r h k)
    {i} (n : a.u i ⬝ᵥ z ≠ 0) : t = a.t i := by
  have e := a.equations.mp m i
  change a.u i ⬝ᵥ (t • z) = a.t i * (a.u i ⬝ᵥ z) at e
  rw [dotProduct_smul,smul_eq_mul] at e
  exact mul_right_cancel₀ n e

omit a in
theorem root_iff {t : ℂ} : Root r h k t ↔ ¬ Function.Injective (value r h k t) := by
  rw [injective_iff_map_eq_zero]
  constructor
  · rintro ⟨z,n,m⟩ p
    exact n (congrArg Prod.fst (congrArg Subtype.val
      (p ⟨_,m⟩ (show t • z - t • z = 0 from sub_self _))))
  intro p
  push Not at p
  obtain ⟨x,e,n⟩ := p
  rw [value_eq,sub_eq_zero] at e
  have m := x.property
  have b : x.val = (x.val.1,t • x.val.1) := Prod.ext rfl e
  exact ⟨_,fun u => n (Subtype.ext (b.trans (by rw [u,smul_zero];rfl))),b ▸ m⟩

theorem at_value {t : ℂ} (i) (x : Centers r h k) :
    a.u i ⬝ᵥ value r h k t x = (a.t i - t) * (a.u i ⬝ᵥ x.val.1) := by
  rw [value_eq,dotProduct_sub,dotProduct_smul,smul_eq_mul,a.equations.mp x.property i,sub_mul]

theorem ordinary_range {i} (n : ¬Root r h k (a.t i)) :
    LinearMap.range (value r h k (a.t i)) = perp (a.u i) := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨x,rfl⟩
    change a.u i ⬝ᵥ value r h k (a.t i) x = 0
    rw [a.at_value,sub_self,zero_mul]
  rw [perp_dim (a.nz i),LinearMap.finrank_range_of_inj (not_not.mp (root_iff.not.mp n)),
    a.dimension]

end Five

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Five.root_iff
#print axioms Rank41.Radial.Quint.Five.ordinary_range
