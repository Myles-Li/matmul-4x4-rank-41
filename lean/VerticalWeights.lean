import VerticalLabels

/-! # The two pure coefficients attached to a label -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

def vectorAt (d : Chart t) (u : r.pairSpace) (x y : Words 40) (i : Fin 40) : V :=
  x i • rowColumn t d.f u + y i • rowColumn t d.j u

theorem vector_orthogonal (d : Chart t) (u : r.pairSpace) (x y : Words 40) (i : Fin 40) :
    r.y ⬝ᵥ vectorAt (d := d) u x y i = 0 := by
  rw [vectorAt,dotProduct_add,dotProduct_smul,dotProduct_smul,column_orthogonal,
    column_orthogonal,smul_zero,smul_zero,zero_add]

theorem flat_relation (p : d.Intact) {u : r.pairSpace} {x y l : Words 40}
    (c : Carries r.F r.i r.j (v.mixed u) l)
    (h : Carries r.F r.i r.j (rowTerm v.z v.s) x)
    (k : Carries r.F r.i r.j (rowTerm v.z v.w) y)
    {i : Fin 40} (f : i ∈ v.flat) (a : i ∉ r.I) {M : Mat4} (m : M ∈ v.input) :
    r.F.right i (vecMulVec v.z (v.residual u M)) + v.form i (M *ᵥ vectorAt (d := d) u x y i) = 0 := by
  have j := congrFun (v.relation c h k m (v.zero p m).1 (v.zero p m).2) i
  change r.F.left i M * l i = ev _ _ _ (vecMulVec v.z (v.residual u M)) i +
    v.form i (M *ᵥ rowColumn t d.f u) * x i + v.form i (M *ᵥ rowColumn t d.j u) * y i at j
  rw [(v.flat_iff _).mp f M m,zero_mul,ev,
    if_neg (fun q => a (r.ij_subset (by simpa using q)))] at j
  rw [vectorAt,mulVec_add,mulVec_smul,mulVec_smul,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  linear_combination -j

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.flat_relation
