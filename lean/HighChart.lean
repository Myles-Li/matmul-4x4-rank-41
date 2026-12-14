import CubExclusion
import Transmitting

/-! # The high-dimensional alternatives after the cubic exclusion -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


theorem Selected.cubic {r : Radial 40} (o : r.Selected)
    (d : finrank ℂ r.simult = 16) (e : finrank ℂ r.E = 3) (f : finrank ℂ r.pairSpace = 6) :
    False := Cub.exclude r o.toRich o.generic d e f

def ManyRows := 4 * finrank ℂ r.Q + 3 ≤ 3 * finrank ℂ r.G

def Seventeen := finrank ℂ r.simult = 17 ∧ finrank ℂ r.E = 3 ∧
  finrank ℂ r.H = 3 ∧ finrank ℂ r.pairSpace = 6 ∧ finrank ℂ r.Q = 4 ∧ finrank ℂ r.G = 6

theorem Selected.high {r : Radial 40} (o : r.Selected) (f : r.BroadColumns)
    (d : 16 ≤ finrank ℂ r.simult) : r.ManyRows ∨ r.Seventeen := by
  obtain ⟨_,_,_,_,h⟩ := o.limits.front f d
  rcases h with q | ⟨a,b,⟨c,g,i⟩ | ⟨c,_⟩⟩
  · exact Or.inl q
  · have l := o.limits.dc
    exact Or.inr ⟨c,b,i,a,by omega,g⟩
  · exact (o.cubic c b a).elim

theorem Mirror.opposite {r s : Radial 40} (m : r.Mirror s)
    (o : r.Selected) (p : s.Selected) (d : 16 ≤ finrank ℂ r.simult) :
    16 ≤ finrank ℂ s.simult ∧ finrank ℂ s.pairSpace ≤ 6 := by
  have a : 16 ≤ finrank ℂ s.simult := by
    by_contra! h
    obtain ⟨_,b,c⟩ := o.limits.high d
    exact (not_le.mpr c) (r.reverse_small m p.reg (by decide) (by omega) b)
  exact ⟨a,(p.limits.high a).1⟩

end Rank41.Radial

#print axioms Rank41.Radial.Selected.high
#print axioms Rank41.Radial.Mirror.opposite
