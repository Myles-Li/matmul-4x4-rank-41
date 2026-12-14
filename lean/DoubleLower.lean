import DoubleExample

/-! # A lower bound for matched pairs of quintics -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Equations
variable (e : Equations)

theorem paired_bound : rk e.pairMap ≤ 156 := by
  have k := paired_rank e.pairMap exampleData.pairMap e.relationsPair exampleData.relationsPair
    e.pair_zero exampleData.pair_zero (e.cross exampleData) example_inj
  rw [links_dim,inputs_dim] at k
  omega

def pairedSolutions := (LinearMap.range e.pairMap).dualAnnihilator

theorem matched_twelve : 12 ≤ finrank ℂ e.pairedSolutions := by
  have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range e.pairMap)
  have c : finrank ℂ Triple = 168 := by
    rw [finrank_prod,dim_binary,dim_forms]
    decide
  rw [c] at h
  have b := e.paired_bound
  unfold rk at b
  unfold pairedSolutions
  omega

end Equations

end Rank41.Ten

#print axioms Rank41.Ten.Equations.matched_twelve
