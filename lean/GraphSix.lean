import SpectralTriple
import RootQuadratic
import Lower38

/-! # The four-row graph needs at least six output errors -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


theorem graph_six (g : r.Strong) (sm : Pencil.Smooth r.F r.y)
    (e : finrank ℂ r.E = 4) (h : finrank ℂ r.H = 4) (j : finrank ℂ r.J ≤ 5) :
    finrank ℂ r.pairSpace ≤ 6 := by
  by_contra! large
  have full := r.full_H h.ge
  obtain ⟨K,k⟩ := r.row_action full (r.graph_if_equal (e.trans h.symm).le)
  obtain ⟨a,b,c,p,q,s,ha,hb,hc⟩ :=
    split_roots K (r.action_large k large)
      (fun _ _ _ nz root => r.no_chain g.cov full k (by omega) nz root)
  obtain ⟨u,v,d⟩ := g.row
  have test (t : ℂ) (ht : K.HasEigenvalue t) :
      (r.A (vecMulVec r.p u) - t) * (r.N (vecMulVec r.p v) - t) -
      r.N (vecMulVec r.p u) * r.A (vecMulVec r.p v) = 0 := by
    obtain ⟨x,hx⟩ := ht.exists_hasEigenvector
    exact r.root_formula g.cov full k sm (by omega) d hx.apply_eq_smul hx.2
  exact quadratic_two p q s (test _ ha) (test _ hb) (test _ hc)

end Rank41.Radial

#print axioms Rank41.Radial.graph_six
