import SweepRank

/-! # Radial matrices detect the local coefficients -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


namespace Chart

def decodeMap : Mat4 →ₗ[ℂ] Six →ₗ[ℂ] V where
  toFun M := (readAt r.F M).comp d.row
  map_add' M N := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearMap.add_apply,readAt_eq,
      ← Seven.decodeAt_eq (r := r),map_add]
  map_smul' c M := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,readAt_eq,
      ← Seven.decodeAt_eq (r := r),map_smul,RingHom.id_apply]

def Detect (b : V) := ∀ x, d.radial b x = 0 →
  (∀ a : V, vecMulVec a b ∈ firstSlot r → d.decodeMap (vecMulVec a b) x = 0) → x = 0

theorem detect_here : d.Detect r.y := by
  intro x k h
  have l := (t.slice_iff _).mp (d.slices x).property
  obtain ⟨z,a⟩ := t.exact_base d.two l.1 ((d.radial_kernel _ _).mp k)
  have w (b : V) (p : vecMulVec b r.y ∈ firstSlot r) :
      t.R (vecMulVec b r.y) z = 0 := by
    rw [← t.core_y,← t.base_decode,a]
    exact h b p
  have nz : z = 0 := t.row_inj (by
    rw [map_zero]
    exact Prod.ext (w r.x (first_iff.mpr (Slc.X_open r))) (w r.p (first_iff.mpr (Slc.P_open r))))
  apply d.row_inj
  rw [map_zero,← show t.base z = d.row x from a,nz,map_zero]

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.detect_here
