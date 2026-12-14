import CohortPlaneKnown

/-! # The plane attached to a regular scalar direction -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} 
open CoefficientRankSum RectangularCompletion
open scoped Classical


namespace Chart
variable (d : Chart t)

def direction : Submodule ℂ V := (muted t d.j).map (signal 40 d.f)

theorem dim_direction : finrank ℂ d.direction = finrank ℂ (muted t d.j) := by
  have k : muted t d.j ⊓ LinearMap.ker (signal 40 d.f) = ⊥ :=
    bot_unique fun _ h => d.joint_faith d.joint h.1.1 h.2 h.1.2
  have a := Twv.balance (muted t d.j) (signal 40 d.f)
  rwa [k,finrank_bot,add_zero] at a

variable {d} {Z : Tensor 40}

theorem Regular.full (p : d.Regular Z) : LinearMap.range Z = muted t d.j := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact cut_at p.cut_mem v
  intro u h
  obtain ⟨M,q⟩ := p.fill (R := (LinearMap.proj 0 : V →ₗ[ℂ] ℂ).smulRight u)
    (fun c => (muted t d.j).smul_mem _ h)
  exact ⟨vecMul (Seven.axis 0) M.val,by rw [← q];simp [Seven.axis]⟩

theorem Regular.on_plane (p : d.Regular Z) {M : firstSlot r} (v : M ∈ zeroRows r Z) :
    M.val ∈ vanishOn d.direction := by
  apply vanishOn_iff.mpr
  rintro _ ⟨s,h,rfl⟩
  obtain ⟨c,rfl⟩ := p.full.ge h
  apply dot_tests
  intro a
  rw [dotProduct_mulVec,← shape_eq,symmetric _ ((t.pool_iff _).mp p.cut_mem.1).1,shape_eq,
    zeroRows_iff.mp v,map_zero,dotProduct_zero]

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Regular.full
#print axioms Rank41.Ten.Chart.Regular.on_plane
