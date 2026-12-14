import TenEqual

/-! # Commuting operators on the twelve-dimensional space -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Chart
variable (d : Chart t)

def rise : third t ≃ₗ[ℂ] fourth t :=
  (LinearEquiv.ofBijective _ d.contraction_ranks.2.1).symm

def again : fourth t ≃ₗ[ℂ] fifth t :=
  (LinearEquiv.ofBijective _ d.contraction_ranks.2.2).symm

def move : V →ₗ[ℂ] End ℂ (third t) where
  toFun a := (contract (third t) a).comp d.rise.toLinearMap
  map_add' a b := LinearMap.ext fun x => Subtype.ext ((d.rise x).val.map_add a b)
  map_smul' z a := LinearMap.ext fun x => Subtype.ext ((d.rise x).val.map_smul z a)

theorem unit (x : third t) : d.move r.y x = x :=
  (LinearEquiv.ofBijective _ d.contraction_ranks.2.1).apply_symm_apply x

theorem swap (x : third t) (a b : V) : (d.move a x).val b = (d.move b x).val a :=
  (d.rise x).property.2 a b

theorem read (x : third t) (a : V) : (d.move a x).val r.y = x.val a := by
  rw [d.swap,d.unit]

theorem moved (x : third t) (a : V) :
    d.rise (d.move a x) = contract (fourth t) a (d.again (d.rise x)) := by
  let z := d.again (d.rise x)
  have eq : z.val r.y = (d.rise x).val := congrArg Subtype.val
    ((LinearEquiv.ofBijective _ d.contraction_ranks.2.2).apply_symm_apply (d.rise x))
  apply d.contraction_ranks.2.1.1
  apply Subtype.ext
  change (d.move r.y (d.move a x)).val = z.val a r.y
  rw [d.unit,z.property.2,eq]
  rfl

theorem twice (a b : V) (x : third t) :
    (d.move a (d.move b x)).val = (d.again (d.rise x)).val b a :=
  LinearMap.congr_fun (congrArg Subtype.val (d.moved x b)) a

theorem commute (a b : V) (x : third t) :
    d.move a (d.move b x) = d.move b (d.move a x) :=
  Subtype.ext ((d.twice a b x).trans
    (((d.again (d.rise x)).property.2 b a).trans (d.twice b a x).symm))

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.read
#print axioms Rank41.Ten.Chart.commute
