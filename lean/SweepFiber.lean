import SweepBasis

/-! # The four-dimensional radial target -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


namespace Chart

def radial : V →ₗ[ℂ] Six →ₗ[ℂ] Two :=
  (LinearMap.compRight ℂ (d.f.prod d.j)).comp ((d.row.lcomp ℂ Bil).comp (pulse 40))

theorem radial_at (b : V) (x : Six) :
    d.radial b x = (d.f.prod d.j) (pulse 40 b (d.row x)) := rfl

theorem radial_kernel (b : V) (x : Six) :
    d.radial b x = 0 ↔ pulse 40 b (d.row x) = 0 := by
  rw [d.radial_at]
  exact ⟨fun k => d.joint _ (d.closed _ (d.slices x).property b)
    (congrArg Prod.fst k) (congrArg Prod.snd k),fun k => by rw [k,map_zero]⟩

theorem radial_zero {b : V} {x : TenSpace} (z : d.family x b = 0) (a : V) :
    d.radial b (d.family x a) = 0 := by
  have h : d.term x ∈ t.pool := (d.coefficients x).property
  rw [d.radial_kernel,d.row_family,((t.pool_iff _).mp h).1.switch,← d.row_family,z,
    map_zero,map_zero]

theorem radial_rank : rk (d.radial r.y) = 2 := by
  let L := d.f.prod d.j
  have h : LinearMap.range (d.radial r.y) = t.live.map L := by
    rw [← t.slice_live d.two d.wide]
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨_,⟨_,(d.slices x).property,rfl⟩,rfl⟩
    rintro _ ⟨_,⟨s,a,rfl⟩,rfl⟩
    obtain ⟨x,k⟩ := d.slices.surjective ⟨s,a⟩
    exact ⟨x,by rw [d.radial_at,show d.row x = s from congrArg Subtype.val k]⟩
  have z : t.live ⊓ LinearMap.ker L = ⊥ := bot_unique fun _ p =>
    d.joint _ p.1 (congrArg Prod.fst (LinearMap.mem_ker.mp p.2))
      (congrArg Prod.snd (LinearMap.mem_ker.mp p.2))
  have a := balance t.live L
  rwa [z,finrank_bot,add_zero,d.live,← h] at a

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.radial_rank
#print axioms Rank41.Ten.Chart.radial_zero
