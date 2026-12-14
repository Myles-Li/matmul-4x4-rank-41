import NineProduct

/-! # Elementary inputs on the dual of the cyclic module -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


abbrev DualX := Dual ℂ X
abbrev Source (r : Radial 40) := DualX →ₗ[ℂ] firstSlot r
abbrev Target := X →ₗ[ℂ] V

def unitX (i : Fin 7) : X := Pi.single i 1
def coord (i : Fin 7) : DualX := LinearMap.proj i

theorem basis_sum (x : X) : ∑ i, coord i x • unitX i = x := by
  funext k
  simp [coord,unitX,Finset.sum_apply,Pi.single_apply]

theorem dual_sum (l : DualX) : ∑ i, l (unitX i) • coord i = l := by
  apply LinearMap.ext
  intro x
  conv_rhs => rw [← basis_sum x,map_sum]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_smul,smul_eq_mul,mul_comm]

section
variable {W Z : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]

def simple (x : X) : W →ₗ[ℂ] DualX →ₗ[ℂ] W where
  toFun w := (LinearMap.applyₗ x : DualX →ₗ[ℂ] ℂ).smulRight w
  map_add' _ _ := LinearMap.ext fun _ => smul_add _ _ _
  map_smul' c u := LinearMap.ext fun l => smul_comm (l x) c u

theorem simple_apply (x : X) (w : W) (l : DualX) : simple x w l = l x • w := rfl

theorem expansion (f : DualX →ₗ[ℂ] W) : f = ∑ i, simple (unitX i) (f (coord i)) := by
  apply LinearMap.ext
  intro l
  conv_lhs => rw [← dual_sum l,map_sum]
  simp only [map_smul,LinearMap.sum_apply,simple_apply]

def pairWith (g : X →ₗ[ℂ] W →ₗ[ℂ] Z) : (DualX →ₗ[ℂ] W) →ₗ[ℂ] Z :=
  ∑ i, (g (unitX i)).comp (LinearMap.applyₗ (coord i))

theorem pair_simple (g : X →ₗ[ℂ] W →ₗ[ℂ] Z) (x : X) (w : W) :
    pairWith g (simple x w) = g x w := by
  conv_rhs => rw [← basis_sum x,map_sum,LinearMap.sum_apply]
  simp only [pairWith,LinearMap.sum_apply,LinearMap.comp_apply,map_smul,LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun i _ => map_smul (g (unitX i)) (coord i x) w

end


end Rank41.Nine

#print axioms Rank41.Nine.expansion
#print axioms Rank41.Nine.pair_simple
