import NineFaces

/-! # Dimension and rank on the restricted system -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


abbrev rim (t : Twv.Frame r) :=
  (layer t ⊓ LinearMap.ker (LinearMap.applyₗ r.y) : Submodule ℂ (Tensor 40))

theorem image_rank {X Y : Type} [AddCommMonoid X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {T : V →ₗ[ℂ] X} {F : V →ₗ[ℂ] Y}
    (k : ∀ c, T c = 0 → F c = 0) : rk F ≤ finrank ℂ (LinearMap.range T) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  exact rk_mono (a := T) k

namespace Section
variable (d : Section r s t)
include d

theorem rim_iff (T : Tensor 40) : T ∈ rim t ↔ ∃ u ∈ r.onPlane s.p, t.field u = T := by
  constructor
  · rintro ⟨⟨h,n⟩,k⟩
    obtain ⟨u,rfl⟩ := t.exact_field d.chart.chosen.two ((t.pool_iff _).mp h).1 k
    have a : t.A (axis0 r) u = 0 := t.base_inj ((show t.field u (axis0 r) = 0 from n).trans
      (map_zero _).symm)
    refine ⟨u,?_,rfl⟩
    rw [← plane_eq d.chart.toMirror d.silent]
    change r.slice (axis0 r) u = 0
    rw [← t.read,a,map_zero]
  rintro ⟨u,h,rfl⟩
  exact ⟨d.core h,t.field_y _⟩

theorem rim_dim : finrank ℂ (rim t) = 2 := by
  have eq : atPoint (rim t) t.b = (r.onPlane s.p).map t.base := by
    apply le_antisymm
    · rintro _ ⟨T,h,rfl⟩
      obtain ⟨u,p,rfl⟩ := (d.rim_iff _).mp h
      exact ⟨u,p,(t.field_b u).symm⟩
    rintro _ ⟨u,h,rfl⟩
    exact ⟨_,(d.rim_iff _).mpr ⟨u,h,rfl⟩,t.field_b u⟩
  have z : rim t ⊓ LinearMap.ker (LinearMap.applyₗ t.b) = ⊥ := by
    apply bot_unique
    rintro T ⟨h,k⟩
    obtain ⟨u,_,rfl⟩ := (d.rim_iff _).mp h
    have l : t.field u t.b = 0 := k
    rw [t.field_b] at l
    have b := t.base_inj (l.trans (map_zero _).symm)
    rw [Submodule.mem_bot]
    apply LinearMap.ext
    intro c
    rw [t.field_eq,b,map_zero,map_zero]
    rfl
  let _ := tensor_finite (n := 40)
  have h := balance (rim t) (LinearMap.applyₗ t.b)
  unfold atPoint at eq
  rw [eq,mono_dim _ t.base_inj,← plane_eq d.chart.toMirror d.silent,
    d.two,z,finrank_bot,add_zero] at h
  exact h.symm

theorem layer_dim (k : RegularAt r.F r.y) : finrank ℂ (layer t) = 6 := by
  let _ := tensor_finite (n := 40)
  have h := balance (layer t) (LinearMap.applyₗ r.y)
  change finrank ℂ (faces t) + finrank ℂ (rim t) = _ at h
  rw [d.face_dim k,d.rim_dim] at h
  exact h.symm

theorem rim_rank {T : Tensor 40} (h : T ∈ rim t) (n : T ≠ 0) : 2 ≤ finrank ℂ (LinearMap.range T) := by
  obtain ⟨u,_,rfl⟩ := (d.rim_iff _).mp h
  have p : u ≠ 0 := by
    intro z
    apply n
    apply LinearMap.ext
    intro c
    rw [t.field_eq,z,map_zero,map_zero]
    rfl
  have j := grid_rank d.chart.no p
  refine j.trans (image_rank (T := t.field u) ?_)
  intro c a
  have b : t.A c u = 0 := t.base_inj ((show t.field u c = 0 from a).trans (map_zero _).symm)
  change r.slice c u = 0
  rw [← t.read,b,map_zero]

end Section

end Rank41.Nine

#print axioms Rank41.Nine.Section.layer_dim
#print axioms Rank41.Nine.Section.rim_rank
