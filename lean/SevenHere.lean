import SevenNear

/-! # The two original readings detect all radial coefficients -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y}

namespace Presentation
variable (p : Presentation r m)

open Filter Topology

theorem detects_here {t : Twv.Frame r} {f : TestForm} {m : Model C r.y}
    (p : Presentation r m) (two : r.I.card = 2) (q : t.Seven f)
    (s : ∀ a, p.s a ∈ t.sliceSpace) (l : ∀ a, Twv.signal 40 f (p.s a) = a) :
    p.detects r.y := by
  intro c u a
  have d := (t.slice_iff _).mp (s c)
  have k : pulse 40 r.y (p.s c) = 0 := by
    apply q.1.1 _ d.2.1
    rw [← signal_dot,l,u]
  obtain ⟨z,h⟩ := t.exact_base two d.1 k
  have w (b : V) (e : vecMulVec b r.y ∈ firstSlot r) :
      t.R (vecMulVec b r.y) z = 0 := by
    rw [← t.core_y,← t.base_decode,h,a b e]
  have nz : z = 0 := t.row_inj (by
    rw [map_zero]
    exact Prod.ext (w r.x (first_iff.mpr (Slc.X_open r))) (w r.p (first_iff.mpr (Slc.P_open r))))
  rw [← l c,← h,nz,map_zero,map_zero]

def bil : Mat4 →ₗ[ℂ] End ℂ V where
  toFun M := (readAt r.F M).comp p.s
  map_add' M N := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearMap.add_apply,readAt_eq,← decodeAt_eq,map_add]
  map_smul' c M := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,readAt_eq,← decodeAt_eq,map_smul,
      RingHom.id_apply]

theorem bil_eq (M : Mat4) (a : V) : p.bil M a = decodeRow r.F M (p.s a) := rfl

end Presentation

end Rank41.Seven

#print axioms Rank41.Seven.Presentation.detects_here
