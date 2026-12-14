import ExtraRecord

/-! # A simultaneous generic rank condition for all fixed label partitions -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
variable (F : Square ℂ (Fin 40)) (k : Index)

def checkLine (y : V) : Record →ₗ[ℂ] (Mat4 →ₗ[ℂ] V) × (outside k → V →ₗ[ℂ] ℂ) where
  toFun x := ((atRow y).comp x.1,fun i => (compareMap F k i x).comp (colOuter y))
  map_add' x w := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · exact LinearMap.ext fun M => (atRow y).map_add (x.1 M) (w.1 M)
    change (compareMap F k i (x+w)).comp (colOuter y) = _
    rw [map_add]
    rfl
  map_smul' t x := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · exact LinearMap.ext fun M => (atRow y).map_smul t (x.1 M)
    change (compareMap F k i (t • x)).comp (colOuter y) = _
    rw [map_smul]
    rfl

def checkBoth : V →ₗ[ℂ] restricted F k →ₗ[ℂ] (Mat4 →ₗ[ℂ] V) × (outside k → V →ₗ[ℂ] ℂ) where
  toFun y := (checkLine F k y).domRestrict (restricted F k)
  map_add' y z := by
    apply LinearMap.ext
    intro x
    refine Prod.ext (LinearMap.ext fun M => ?_) (funext fun i => LinearMap.ext fun v => ?_)
    · exact add_vecMul (x.val.1 M) y z
    change compareMap F k i x (vecMulVec v (y+z)) = _ + _
    rw [vecMulVec_add,map_add]
    rfl
  map_smul' t y := by
    apply LinearMap.ext
    intro x
    refine Prod.ext (LinearMap.ext fun M => ?_) (funext fun i => LinearMap.ext fun v => ?_)
    · exact smul_vecMul t y (x.val.1 M)
    change compareMap F k i x (vecMulVec v (t • y)) = t • _
    rw [vecMulVec_smul,map_smul]
    rfl

def accepts (y b : V) :=
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := restricted F k)
  MaxPair (checkBoth F k) y b

def simultaneous (y : V) := ∀ j, ∃ b, accepts F j y b

theorem select_both : Selectable (simultaneous F) := by
  apply finite_conditions
  intro j
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := restricted F j)
  exact max_select (checkBoth F j)

theorem open_both (y : V) (p : simultaneous F y) :
    General (fun b => ∀ j, accepts F j y b) := by
  apply all_general
  intro j
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := restricted F j)
  exact max_general (checkBoth F j) (p j)

end Rank41.Extra

#print axioms Rank41.Extra.select_both
#print axioms Rank41.Extra.open_both
