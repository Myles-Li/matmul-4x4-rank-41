import TwvFormula

/-! # Coordinates for the four-dimensional system -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


abbrev Two := ℂ × ℂ

structure Basis (r : Radial n) extends Frame r where
  zeroCorrection : toFrame.ZeroCorrection
  no : ¬ r.HasPair
  u : r.pairSpace ≃ₗ[ℂ] Two
  p : V ≃ₗ[ℂ] toFrame.sys

namespace Basis
variable (b : Basis r)

def first : r.pairSpace →ₗ[ℂ] ℂ := (LinearMap.fst ℂ ℂ ℂ).comp b.u.toLinearMap
def second : r.pairSpace →ₗ[ℂ] ℂ := (LinearMap.snd ℂ ℂ ℂ).comp b.u.toLinearMap

def coefficient (h : r.pairSpace →ₗ[ℂ] ℂ) : V →ₗ[ℂ] V :=
  LinearMap.pi fun i : Fin 4 => h.comp ((b.toFrame.T (Pi.single i 1)).comp b.p.toLinearMap)

theorem coefficient_eq (h : r.pairSpace →ₗ[ℂ] ℂ) (c v : V) :
    c ⬝ᵥ (b.coefficient h v) = h (b.toFrame.T c (b.p v)) := by
  change ∑ i : Fin 4, c i * h (b.toFrame.T (Pi.single i 1) (b.p v)) = _
  conv_rhs => rw [← coord_sum c,map_sum,LinearMap.sum_apply,map_sum]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]

def C := LinearMap.toMatrix' (b.coefficient b.first)
def D := LinearMap.toMatrix' (b.coefficient b.second)

theorem coord (c v : V) :
    b.u (b.toFrame.T c (b.p v)) = (c ⬝ᵥ (b.C *ᵥ v),c ⬝ᵥ (b.D *ᵥ v)) := by
  rw [C,D,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,
    b.coefficient_eq,b.coefficient_eq]
  rfl

theorem sep (v : V) (x : b.C *ᵥ v = 0) (y : b.D *ᵥ v = 0) : v = 0 := by
  apply b.p.injective
  rw [map_zero]
  apply b.toFrame.T_inj
  intro c
  apply b.u.injective
  rw [b.coord,x,y,dotProduct_zero,map_zero]
  rfl

def col (a d : ℂ) := a • b.C + d • b.D

def func (a d : ℂ) : r.pairSpace →ₗ[ℂ] ℂ := a • b.first + d • b.second

theorem col_eq (a d : ℂ) (c v : V) :
    c ⬝ᵥ (b.col a d *ᵥ v) = b.func a d (b.toFrame.T c (b.p v)) := by
  rw [col,add_mulVec,smul_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,
    dotProduct_smul,C,D,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,
    b.coefficient_eq,b.coefficient_eq]
  rfl

end Basis

end Rank41.Twv

#print axioms Rank41.Twv.Basis.coord
#print axioms Rank41.Twv.Basis.sep
#print axioms Rank41.Twv.Basis.col_eq
