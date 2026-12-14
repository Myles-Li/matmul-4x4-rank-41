import NineLayer

/-! # Three independent evaluations on the common plane -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


abbrev wall (t : Twv.Frame r) :=
  (faces t ⊓ LinearMap.ker (pulse 40 r.y) : Submodule ℂ (Datum 40))

theorem sub_finite {X : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    (S : Submodule ℂ X) : Module.Finite ℂ ↥S := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := X)
  infer_instance

namespace Section
variable (d : Section r s t) (k : RegularAt r.F r.y)

def corner (d : Section r s t) (k : RegularAt r.F r.y) (c : V) :
    r.onPlane s.p →ₗ[ℂ] wall t :=
  ((t.base.comp (t.A c)).domRestrict (r.onPlane s.p)).codRestrict _ (fun u => by
    obtain ⟨U,h,a,_⟩ := d.lifts k u.property c
    refine ⟨⟨_,h,a⟩,?_⟩
    change pulse 40 r.y (t.base (t.A c u.val)) = 0
    rw [pulse_base,t.read_y,map_zero])

include d k

theorem corners : 3 ≤ finrank ℂ (wall t) := by
  let _ := sub_finite (wall t)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥(wall t))
  have nz (u : r.onPlane s.p) (h : u ≠ 0) {a b : ℂ}
      (e : a • d.corner k s.d u + b • d.corner k s.e u = 0) : a = 0 ∧ b = 0 := by
    apply separated d.chart.toMirror t d.chart.no h
    apply Subtype.ext
    apply t.base_inj
    change t.base (a • t.A s.d u.val + b • t.A s.e u.val) = t.base 0
    rw [map_add,map_smul,map_smul,map_zero]
    exact congrArg Subtype.val e
  have l : finrank ℂ (r.onPlane s.p) = 2 := by rw [← plane_eq d.chart.toMirror d.silent];exact d.two
  by_contra! f
  have pos : 0 < finrank ℂ (r.onPlane s.p) := by omega
  have low : finrank ℂ (wall t) ≤ finrank ℂ (r.onPlane s.p) := by omega
  rcases singular_member (A := ↥(r.onPlane s.p)) (B := ↥(wall t)) (d.corner k s.d) (d.corner k s.e) pos low
    with ⟨u,n,h⟩|⟨c,u,n,h⟩
  · exact one_ne_zero (nz u n (a := 1) (b := 0) (by simp [h])).1
  exact one_ne_zero (nz u n (a := -c) (b := 1)
    (by rw [h,one_smul,← add_smul,neg_add_cancel,zero_smul])).2

end Section

end Rank41.Nine

#print axioms Rank41.Nine.Section.corners
