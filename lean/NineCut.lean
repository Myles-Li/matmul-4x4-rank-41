import NineMotion

/-! # The six first inputs on a hyperplane section -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


open Motion

def tailVector (r : Radial 40) : T →ₗ[ℂ] V :=
  (((LinearMap.fst ℂ ℂ ℂ).smulRight r.x + (LinearMap.snd ℂ ℂ ℂ).smulRight r.p).comp tail)

abbrev first (r : Radial 40) := r.panel (axis0 r)
abbrev localSpace (r : Radial 40) := r.onPlane (axis0 r)
abbrev model (t : Twv.Frame r) (u : localSpace r) := t.field u.val
abbrev word (r : Radial 40) (u : localSpace r) := Slc.divide r u.val.val
abbrev weight (r : Radial 40) (u : localSpace r) :=
  (Ten.Horizontal.weight r (word r u)).comp (first r)

theorem weight_eq (u : localSpace r) (x : T) :
    weight r u x = diag r.F (first r x) (word r u) := Ten.Horizontal.weight_apply _ _

theorem model_zero (t : Twv.Frame r) (u : localSpace r) :
    model t u (axis0 r) = 0 := by
  have a : t.A (axis0 r) u.val = 0 := by
    apply t.ok.1
    rw [t.read,map_zero];exact u.property
  rw [model,t.field_eq,a,map_zero]

namespace Section
variable (d : Section r s t)
include d

theorem eq (x : T) : first r x =
    vecMulVec x.1 (axis0 r) + vecMulVec (tailVector r x) r.y := by
  have a := d.silent.2 x.1
  rw [first,panel_apply,surface_apply,adjust_eq,show r.A _ = 0 from a.1,
    show r.N _ = 0 from a.2,zero_smul,zero_smul,sub_zero,sub_zero]
  change _ = _ + vecMulVec (x.2.1 • r.x + x.2.2 • r.p) r.y
  rw [add_vecMulVec,smul_vecMulVec,smul_vecMulVec]

theorem allowed (x : T) : OpenSlot r.F r.i r.j (first r x) := by
  have a := r.panel_off d.chart.front.cov (axis0 r) x
  exact ⟨a _ r.g.ax,a _ r.g.nx⟩

theorem carry (u : localSpace r) :
    Carries r.F r.i r.j (model t u) (word r u) :=
  t.field_carried d.chart.chosen.two _

theorem block (u : localSpace r) (x : T) :
    weight r u x = Slc.record r.F r.i r.j (blocks r.F (first r x) (model t u)) := by
  rw [weight_eq]
  apply Ten.word_eq (first_iff.mpr (d.allowed x)) (d.carry u)
  intro v
  rw [d.eq,vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec,map_add,map_smul,map_smul,
    model_zero,show model t u r.y = 0 from t.field_y _,smul_zero,smul_zero,add_zero]

end Section

end Rank41.Nine

#print axioms Rank41.Nine.Section.eq
#print axioms Rank41.Nine.Section.block
