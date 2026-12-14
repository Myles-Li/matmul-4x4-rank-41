import DoubleRealize

/-! # Two linear functionals on the cubic system -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t} (m : Model d)


abbrev DualX := Module.Dual ℂ X

namespace Model

def reduction : X →ₗ[ℂ] Datum 40 := (LinearMap.applyₗ r.y).comp m.p

def theta (f : TestForm) : DualX := f.comp ((pulse 40 r.y).comp m.reduction)

theorem reduce_at (x : X) : m.reduction x = m.p x r.y := rfl

theorem reduces (x : X) : m.reduction x ∈ t.sliceSpace := by
  have k : m.p x ∈ t.pool := m.sur.le ⟨x,rfl⟩
  exact ((t.pool_iff _).mp k).2 r.y

theorem reduce_shift (a : V) (x : X) : m.reduction (m.A a x) = m.p x a :=
  (m.swap a r.y x).trans (by rw [m.unitA])

theorem theta_shift (f : TestForm) (a : V) (x : X) :
    m.theta f (m.A a x) = f (pulse 40 a (m.reduction x)) := by
  have k : m.p x ∈ t.pool := m.sur.le ⟨x,rfl⟩
  change f (pulse 40 r.y (m.reduction (m.A a x))) = _
  rw [m.reduce_shift,((t.pool_iff _).mp k).1.switch,m.reduce_at]

theorem theta_relation (x : X) : m.theta d.f (m.left x) + m.theta d.j (m.right x) = 0 := by
  have h : (m.p (m.left x),m.p (m.right x)) ∈ d.secondMatch := m.matched.le ⟨x,rfl⟩
  have p := (match_iff.mp h).2 r.y
  have v : signal 40 d.f (m.reduction (m.left x)) + signal 40 d.j (m.reduction (m.right x)) =
      0 := p.2
  have w := congrArg (dotLeft r.y) v
  rw [map_add,map_zero] at w
  change r.y ⬝ᵥ _ + r.y ⬝ᵥ _ = 0 at w
  rw [signal_dot,signal_dot] at w
  exact w

end Model

end Rank41.Ten

#print axioms Rank41.Ten.Model.theta_shift
#print axioms Rank41.Ten.Model.theta_relation
