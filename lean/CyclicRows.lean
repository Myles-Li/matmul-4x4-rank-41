import CyclicSymmetry

/-! # Response maps with channels into the dual -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}

variable {r : Radial 40} {m : Model X y}
abbrev Source (X : Type) [AddCommGroup X] [Module ℂ X] (r : Radial 40) := Dual ℂ X →ₗ[ℂ] firstSlot r
abbrev Target (X : Type) [AddCommGroup X] [Module ℂ X] := X →ₗ[ℂ] V

namespace Model
variable (m : Model X y)

def assembled (h : (Target X)) (x : X) : Mat4 := Matrix.of fun i => h (m.action.op i x)

theorem outer_eval {h : (Target X)} {v : V} (p : ∀ i x, h (m.action.op i x) = v i • h x) (x : X) :
    m.assembled h x = vecMulVec v (h x) := by
  ext i j
  exact congrFun (p i x) j

end Model

structure Rows (r : Radial 40) (m : Model X y) where
  cov : r.Covered
  full : Seven.Model.FullColumn (firstSlot r)
  p : (Source X r) →ₗ[ℂ] (Target X)
  channels : Fin 40 → X →ₗ[ℂ] Dual ℂ X
  central : ∀ i, m.Balanced (channels i)
  linear : ∀ i, ∀ (f : (Source X r)) x, p f (m.action.op i x) = p (f.comp (m.dual.action.op i)) x
  formula : ∀ i ∉ r.I, ∀ f ∈ m.dual.solutions (firstSlot r), ∀ x,
    r.F.left i (f (channels i x)).val = r.F.right i (m.assembled (p f) x)

namespace Rows
variable (w : Rows r m)

def image := (m.dual.solutions (firstSlot r)).map w.p

def shift {D} (d : m.Central D) : Rows r m where
  cov := w.cov
  full := w.full
  p := (D.lcomp ℂ V).comp w.p
  channels i := (w.channels i).comp D
  central i j x := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,d,w.central i]
  linear := by
    intro i f x
    change w.p f (D (m.action.op i x)) = w.p (f.comp (m.dual.action.op i)) (D x)
    rw [d,w.linear]
  formula := by
    intro i u f h x
    change r.F.left i (f (w.channels i (D x))).val = r.F.right i (m.assembled ((w.p f).comp D) x)
    rw [w.formula i u f h]
    have e : m.assembled ((w.p f).comp D) x = m.assembled (w.p f) (D x) := by
      ext j k
      change w.p f (D (m.action.op j x)) k = _
      rw [d];rfl
    rw [e]

end Rows

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Rows.shift
