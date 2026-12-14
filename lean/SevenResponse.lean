import SevenAtomic

/-! # The upper bound for the physical responses -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y}

namespace Presentation
variable (p : Presentation r m)

theorem formula (i : Fin 40) (off : i ∉ r.I) (f : Source r)
    (l : f ∈ m.solutions (firstSlot r)) (x : X) :
    r.F.left i (f (p.channel i x)).val = r.F.right i (m.assembled (p.response f) x) := by
  have e : f = ∑ j : Fin 8, (LinearMap.proj j : X →ₗ[ℂ] ℂ).smulRight (f (Pi.single j 1)) := by
    apply LinearMap.ext
    intro a
    have h : ∑ j, a j • (Pi.single j 1 : X) = a := by
      funext k
      simp [Finset.sum_apply,Pi.single_apply]
    have u := congrArg f h
    rw [map_sum] at u
    rw [LinearMap.sum_apply]
    simpa only [LinearMap.smulRight_apply,LinearMap.proj_apply,map_smul] using u.symm
  have q : p.left i x f = p.right i x f := by
    rw [e,map_sum,map_sum]
    exact Finset.sum_congr rfl fun _ _ => p.atomic _ off x _ _
  change r.F.left i (f _).val = r.F.right i (m.assembled (p.response f) x) +
    p.remainder x (m.evaluation _ f) i at q
  rwa [LinearMap.mem_ker.mp l,map_zero,Pi.zero_apply,add_zero] at q

def rows : Rows r m where
  cov := p.cov
  full := p.full
  p := p.response
  channels := p.channel
  central := p.central
  linear := p.response_shift
  formula := p.formula

theorem response_bound :
    finrank ℂ ((m.solutions (firstSlot r)).map p.response) ≤ 8 := p.rows.upper

end Presentation

end Rank41.Seven

#print axioms Rank41.Seven.Presentation.response_bound
