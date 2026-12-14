import LiftPairCorrection

/-! # Row restrictions and a sufficient condition for lifting -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t} (m : Model d)


def restrictRows (r : Radial 40) (T : Tensor 40) :
    firstSlot r →ₗ[ℂ] Tensor 40 :=
  (LinearMap.compRight ℂ T).comp ((applyMat.comp trMat).domRestrict (firstSlot r))

theorem restrict_at (r : Radial 40) (T : Tensor 40) (M : firstSlot r) (a : V) :
    restrictRows r T M a = T (vecMul a M.val) := by
  change T (M.val.transpose *ᵥ a) = _
  rw [mulVec_transpose]

def zeroRows (r : Radial 40) (T : Tensor 40) := LinearMap.ker (restrictRows r T)

theorem zeroRows_iff {T : Tensor 40} {M : firstSlot r} :
    M ∈ zeroRows r T ↔ ∀ a, T (vecMul a M.val) = 0 := by
  simp only [zeroRows,LinearMap.mem_ker,LinearMap.ext_iff,restrict_at,LinearMap.zero_apply]

structure Chart.Regular (d : Chart t) (Z : Tensor 40) : Prop where
  cut_mem : Z ∈ cut t d.j
  one : finrank ℂ (cut t d.j) ≤ 1
  plane : finrank ℂ (muted t d.j) = 2
  six : finrank ℂ (zeroRows r Z) = 6

namespace Chart
variable {Z : Tensor 40}

theorem Regular.fill (u : d.Regular Z) {R : Tensor 40} (p : ∀ a, R a ∈ muted t d.j) :
    ∃ M : firstSlot r, ∀ a, R a = Z (vecMul a M.val) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  let _ := finite_part (muted t d.j)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := firstSlot r)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥(muted t d.j))
  let L : firstSlot r →ₗ[ℂ] V →ₗ[ℂ] muted t d.j :=
    (LinearMap.compRight ℂ (Z.codRestrict (muted t d.j) (cut_at u.cut_mem))).comp
      ((applyMat.comp trMat).domRestrict (firstSlot r))
  have k : LinearMap.ker L = zeroRows r Z := by
    ext M
    rw [zeroRows_iff,LinearMap.mem_ker,LinearMap.ext_iff]
    apply forall_congr'
    intro a
    rw [← restrict_at]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  have h := L.finrank_range_add_finrank_ker
  rw [k,u.six,Twv.first_dim] at h
  have e : LinearMap.range L = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
    (by rw [finrank_top,finrank_linearMap,dimV,u.plane];omega)
  obtain ⟨M,q⟩ := LinearMap.range_eq_top.mp e (R.codRestrict _ p)
  refine ⟨M,fun a => ?_⟩
  rw [← restrict_at]
  exact congrArg Subtype.val (LinearMap.congr_fun q.symm a)

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Regular.fill
