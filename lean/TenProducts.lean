import TenFree

/-! # The eight quadratic multiples of the two linear equations -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


def products (a b : binary 1) : binary 1 →ₗ[ℂ] binary 2 :=
  ((combine a.val b.val).comp (binary 1).subtype).codRestrict _
    fun w => combine_mem (n := 1) (m := 1) a.property b.property w.property

theorem combine_inj {a b : Duo} (h : minor a b ≠ 0) : Function.Injective (combine a b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u k
  have x : u.1 * a.1 + u.2 * b.1 = 0 := congrArg Prod.fst k
  have y : u.1 * a.2 + u.2 * b.2 = 0 := congrArg Prod.snd k
  apply Prod.ext
  · apply (mul_eq_zero.mp (show u.1 * minor a b = 0 by
      rw [minor]
      linear_combination b.2 * x - b.1 * y)).resolve_right h
  apply (mul_eq_zero.mp (show u.2 * minor a b = 0 by
    rw [minor]
    linear_combination a.1 * y - a.2 * x)).resolve_right h

theorem products_eq (a b : binary 1) (x y : V) :
    products a b (lineForms (x,y)) = up 1 x a + up 1 y b := by
  apply Subtype.ext
  change (letter x * a.val.1 + letter y * b.val.1,letter x * a.val.2 + letter y * b.val.2)
    = (a.val.1 * letter x + b.val.1 * letter y,a.val.2 * letter x + b.val.2 * letter y)
  rw [mul_comm (letter x),mul_comm (letter y),mul_comm (letter x),mul_comm (letter y)]

namespace Chart
variable (d : Chart t) {a b : binary 1}

theorem products_dim (l : PairBasis d.lines a b) :
    finrank ℂ (LinearMap.range (products a b)) = 8 := by
  have i : Function.Injective (products a b) := by
    intro x y e
    exact Subtype.ext (combine_inj (d.free l) (congrArg Subtype.val e))
  rw [LinearMap.finrank_range_of_inj i,dim_binary]
  decide

theorem products_le (l : PairBasis d.lines a b) :
    LinearMap.range (products a b) ≤ d.quadrics := by
  rintro _ ⟨w,rfl⟩
  obtain ⟨⟨x,y⟩,rfl⟩ := line_onto w
  rw [products_eq]
  exact d.quadrics.add_mem (d.multiply_line l.first x) (d.multiply_line l.second y)

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.products_dim
#print axioms Rank41.Ten.Chart.products_le
