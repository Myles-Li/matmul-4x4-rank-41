import SlopeDual

/-! # Any three distinct planes span the inner space when the pencil has no rank drop -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


namespace Chart
variable {d}

theorem in_dual_range {f : Module.Dual ℂ V} {a : ℂ}
    (p : d.planeAt a ≤ LinearMap.ker f) : f ∈ LinearMap.range (d.atSlope a).dualMap := by
  rw [d.slope_kernel] at p
  obtain ⟨l,h⟩ := Extn.factor_ker (d.atSlope a) f fun _ k => p k
  exact ⟨l,LinearMap.ext fun x => (h x).symm⟩

theorem Intact.spreading (p : d.Intact) : d.Spreading := by
  intro a b c ab ac bc
  by_contra bad
  obtain ⟨v,_,n⟩ := SetLike.not_le_iff_exists.mp (fun h => bad (top_unique h))
  obtain ⟨f,k,h⟩ := Submodule.exists_le_ker_of_notMem n
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp h
  obtain ⟨u,w⟩ := sup_le_iff.mp h₁
  let α := (c-b)/(a-b)
  let β := (a-c)/(a-b)
  have aa : α ≠ 0 := div_ne_zero (sub_ne_zero.mpr bc.symm) (sub_ne_zero.mpr ab)
  have bb : β ≠ 0 := div_ne_zero (sub_ne_zero.mpr ac) (sub_ne_zero.mpr ab)
  have i : α+β = 1 := by
    unfold α β
    rw [← add_div,show c-b+(a-c)=a-b by ring,div_self (sub_ne_zero.mpr ab)]
  have j : α*a+β*b = c := by
    unfold α β
    have l := sub_ne_zero.mpr ab
    field_simp
    ring
  have dim : finrank ℂ (Module.Dual ℂ d.Relations) = 2 := by
    rw [Subspace.dual_finrank_eq,d.relations_dim]
  have z := triple_zero dim (p.injective a) (p.independent ab) aa bb
    (interpolation (d := d) i j) (in_dual_range u) (in_dual_range w) (in_dual_range h₂)
  exact k (LinearMap.congr_fun z v)

theorem Intact.finite (p : d.Intact) : d.usable.Finite := finite_usable p.spreading

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Intact.finite
