import LinkFormula
import OrbitBound

/-! # The twelve-dimensional bound for the matched system -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t} (m : Model d)


namespace Model

def input : Cyclic.Motion DualX r.y :=
  (Cyclic.Motion.mk m.B m.unitB m.commB).dual

def output : Cyclic.Motion DualX r.y :=
  (Cyclic.Motion.mk m.A m.unitA m.commA).dual

def equations : Cyclic.Equations r m.input m.output where
  cov := t.cov
  full := Seven.full_column d.eligible
  response := m.response
  channel := m.channel
  central i k l := m.channel_shift i (Seven.axis k) l
  linear k := m.response_shift (Seven.axis k)
  formula := m.formula

theorem response_bound :
    finrank ℂ ((LinearMap.ker m.evaluation).map m.response) ≤ 12 := by
  have k := m.equations.upper
  rw [Subspace.dual_finrank_eq,dimX] at k
  exact k

end Model

end Rank41.Ten

#print axioms Rank41.Ten.Model.response_bound
