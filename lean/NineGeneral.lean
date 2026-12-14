import NineEnvelope
import NineCross

/-! # Simultaneous rank conditions on the selected two-plane -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


namespace H
open Ten.Horizontal

def peak (W : Submodule ℂ Mat4) : V →ₗ[ℂ] W →ₗ[ℂ] V where
  toFun b := (atRow b).domRestrict W
  map_add' a b := LinearMap.ext fun M => add_vecMul M.val a b
  map_smul' c a := LinearMap.ext fun M => smul_vecMul c a M.val

theorem select_peak (W : Submodule ℂ Mat4) : Selectable (Ten.Horizontal.Peak W) := by
  have h := select_linear_monoid (peak W)
  have e (b) : LinearMap.range (peak W b) = W.map (atRow b) :=
    LinearMap.range_domRestrict W (atRow b)
  rw [show Ten.Horizontal.Peak W = fun b => ∀ c, finrank ℂ (LinearMap.range (peak W c)) ≤
      finrank ℂ (LinearMap.range (peak W b)) by
    funext b
    apply propext
    apply forall_congr'
    intro c
    rw [e,e]]
  exact h

def ranks (F : Formula40) (y : V) :=
  RegularAt F y ∧ ∀ p : Indices, Ten.Horizontal.Peak (envelope F p.1 p.2) y ∧
    ∀ I : Masks, Ten.Horizontal.Peak (isolated F (perp (normal F p.1 p.2)) I) y

theorem select (F : Formula40) : Selectable (ranks F) :=
  (select_regular F).and (all_selectable (fun p : Indices => fun y =>
    Ten.Horizontal.Peak (envelope F p.1 p.2) y ∧ ∀ I : Masks,
      Ten.Horizontal.Peak (isolated F (perp (normal F p.1 p.2)) I) y) (fun p =>
    (select_peak _).and (all_selectable (fun I => Ten.Horizontal.Peak
      (isolated F (perp (normal F p.1 p.2)) I)) fun _ => select_peak _)))

def walls (F : Formula40) (p : Indices × Masks) : Submodule ℂ V :=
  ann (perp (normal F p.1.1 p.1.2) ⊓
    ⨅ M : ↥(firstSpace F p.1.1 p.1.2 ⊓ Ten.firstZero F p.2 : Submodule ℂ Mat4),
      LinearMap.ker M.val.mulVecLin)

end H

structure General (r s : Radial 40) (t : Twv.Frame r) : Prop extends Section r s t where
  reg : RegularAt r.F r.y
  peak : Ten.Horizontal.Peak (region r) r.y
  masks : ∀ I, Ten.Horizontal.Peak (isolated r.F (horizontal r) I) r.y
  avoids : Outside (H.walls r.F) r.y

theorem general (F : Formula40) (c : Correct F) :
    ∃ (r s : Radial 40) (t : Twv.Frame r), General r s t := by
  obtain ⟨r,s,t,d,⟨k,m⟩,a⟩ := reduction H.ranks H.select H.walls F c
  exact ⟨r,s,t,d,k,(m (r.i,r.j)).1,(m (r.i,r.j)).2,a⟩

end Rank41.Nine

#print axioms Rank41.Nine.H.select
#print axioms Rank41.Nine.general
