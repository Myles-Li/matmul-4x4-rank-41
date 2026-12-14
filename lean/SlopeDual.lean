import SlopeQuotient

/-! # No proportional dual evaluations when every member is onto -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


namespace Chart
variable {d}

theorem Intact.injective (p : d.Intact) (a : ℂ) :
    Function.Injective (d.atSlope a).dualMap := by
  intro x y e
  apply LinearMap.ext
  intro z
  obtain ⟨v,rfl⟩ := p (1,a) (by simp) z
  exact LinearMap.congr_fun e v

theorem Intact.independent (p : d.Intact) {a b : ℂ} (h : a ≠ b)
    (x : Module.Dual ℂ d.Relations) (n : x ≠ 0) (c : ℂ) :
    (d.atSlope b).dualMap x ≠ c • (d.atSlope a).dualMap x := by
  intro e
  have v : (1-c,b-c*a) ≠ (0 : Two) := by
    intro k
    have q : 1-c = 0 := congrArg Prod.fst k
    have l : b-c*a = 0 := congrArg Prod.snd k
    rw [← sub_eq_zero.mp q,one_mul] at l
    exact h (sub_eq_zero.mp l).symm
  apply n
  apply LinearMap.ext
  intro z
  obtain ⟨u,rfl⟩ := p _ v z
  have j : x (d.atSlope b u) = c • x (d.atSlope a u) := LinearMap.congr_fun e u
  have k : d.pencil (1-c,b-c*a) u = d.atSlope b u - c • d.atSlope a u := by
    rw [d.slope_apply,d.slope_apply,← map_smul,← map_sub]
    apply congrArg d.signals.mkQ
    change ((1-c) • u,(b-c*a) • u) = (u,b • u) - c • (u,a • u)
    rw [sub_smul,sub_smul,one_smul,mul_smul]
    rfl
  rw [k,map_sub,map_smul,j,sub_self];rfl

theorem interpolation {a b c s t : ℂ} (h : s+t=1) (k : s*a+t*b=c)
    (x : Module.Dual ℂ d.Relations) :
    (d.atSlope c).dualMap x = s • (d.atSlope a).dualMap x + t • (d.atSlope b).dualMap x := by
  apply LinearMap.ext
  intro u
  change x (d.atSlope c u) = s • x (d.atSlope a u) + t • x (d.atSlope b u)
  rw [← map_smul x,← map_smul x,← map_add x,d.slope_apply,d.slope_apply,d.slope_apply,
    ← map_smul d.signals.mkQ,← map_smul d.signals.mkQ,← map_add d.signals.mkQ]
  apply congrArg (fun j => x (d.signals.mkQ j))
  apply Prod.ext
  · change u = s • u + t • u
    rw [← add_smul,h,one_smul]
  change c • u = s • a • u + t • b • u
  rw [smul_smul,smul_smul,← add_smul,k]

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Intact.independent
#print axioms Rank41.Ten.Chart.interpolation
