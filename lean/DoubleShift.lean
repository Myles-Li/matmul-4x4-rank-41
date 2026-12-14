import DoubleAction

/-! # The commuting action on matching pairs -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Chart
variable (d : Chart t)

def shift : V →ₗ[ℂ] End ℂ d.thirdMatch where
  toFun := d.parallelShift
  map_add' a b := LinearMap.ext fun x => d.match_ext
    (LinearMap.congr_fun (map_add d.move a b) (d.firstPart x))
    (LinearMap.congr_fun (map_add d.move a b) (d.lastPart x))
  map_smul' c a := LinearMap.ext fun x => d.match_ext
    (LinearMap.congr_fun (map_smul d.move c a) (d.firstPart x))
    (LinearMap.congr_fun (map_smul d.move c a) (d.lastPart x))

theorem shift_first (a : V) (x : d.thirdMatch) :
    d.firstPart (d.shift a x) = d.move a (d.firstPart x) := rfl

theorem shift_last (a : V) (x : d.thirdMatch) :
    d.lastPart (d.shift a x) = d.move a (d.lastPart x) := rfl

theorem shift_unit (x : d.thirdMatch) : d.shift r.y x = x :=
  d.match_ext (d.unit _) (d.unit _)

theorem shift_commute (a b : V) (x : d.thirdMatch) :
    d.shift a (d.shift b x) = d.shift b (d.shift a x) :=
  d.match_ext (d.commute a b _) (d.commute a b _)

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.shift_unit
#print axioms Rank41.Ten.Chart.shift_commute
