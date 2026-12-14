import VerticalFactors

/-! # The square identity as a representation by products of linear forms -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Vertical.Witness
variable {v : Vertical d} (w : v.Witness)


def values (a : V) : Words 40 := fun i => v.form i a * w.second i a

theorem inside (p : d.Intact) (a : V) : w.values a ∈ native r v.flat := by
  apply (Rank41.off_iff _ _).mpr
  intro i h
  change v.form i a * w.second i a = 0
  rcases Finset.mem_union.mp h with k | k
  · rw [second,LinearMap.comp_apply,LinearMap.comp_apply,atCol_apply,w.outside p
      (Finset.mem_compl.mp k),mulVec_zero,map_zero,mul_zero]
  rw [anchor k,zero_mul]

theorem product (a : V) :
    w.values a = Twv.diag r.F (v.lift a) (w.aux (v.lift a)) := by
  funext i
  change v.form i a * w.second i a = v.form i a * (w.aux (v.lift a) i)
  congr 1
  change v.form i (v.lift a *ᵥ w.column i) = _
  rw [column,vectorAt,mulVec_sub,mulVec_smul,mulVec_smul,mulVec_add,mulVec_smul,
    mulVec_smul,v.lift_at,map_sub,map_smul,map_smul,map_add,map_smul,map_smul]
  simp only [aux,two_nsmul,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  change _ = v.form i a * w.l i -
    ((v.form i _ * w.x i + v.form i _ * w.y i) + (v.form i _ * w.x i + v.form i _ * w.y i))
  ring

theorem identity (a : V) : out r.F (w.values a) = 2 • vecMulVec a (w.q a) := by
  rw [w.product]
  exact (w.square (v.lift_mem a)).trans (by rw [v.lift_at];rfl)

end Vertical.Witness
end Rank41.Ten

#print axioms Rank41.Ten.Vertical.Witness.inside
#print axioms Rank41.Ten.Vertical.Witness.identity
