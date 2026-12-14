import QuintSavings

/-! # Exclusion of six dimensions of single-group tests -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv

namespace Parallel
variable {μ : ℂ} {v : V} (a : Parallel r s μ v)
include a


theorem seven : 7 ≤ finrank ℂ (envelope r) := by
  by_contra! d
  have u : envelope r = r.firstPanel := by
    symm
    apply Submodule.eq_of_le_of_finrank_le le_sup_left
    rw [a.counts.2.2.2.2]
    omega
  have k : ∀ C ∈ r.firstPanel, r.nextTest C ∈ r.firstPanel := fun C m =>
    u.le (Submodule.mem_sup_right (show r.nextTest C ∈ r.firstPanel.map r.nextTest from
      ⟨C,m,rfl⟩))
  obtain ⟨f,h,t⟩ := a.ordinary_groups le_rfl k (k := 4) a.counts.2.2.2.2.ge
  have y (i) := (t i).1
  have b (i) : ∃ D ≤ orth r (LinearMap.range (blend r v)), Located D (r.cohort (f i)) ∧
      4 ≤ finrank ℂ D := by
    obtain ⟨w,n,m⟩ := (t i).2
    exact a.ordinary n m
  obtain ⟨D,l,p,_,m⟩ := accumulate h b
  obtain ⟨E,q,j,z⟩ := a.saving
  have g := (Submodule.finrank_mono (sup_le l q)).trans (a.budget a.nv)
  rw [p.sum j (away y)] at g
  exact (by decide : ¬4 * 4 + 4 ≤ 19) ((Nat.add_le_add m z).trans g)

end Parallel

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Parallel.seven
