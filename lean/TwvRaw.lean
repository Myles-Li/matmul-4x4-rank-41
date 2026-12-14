import SlcWords

/-! # Undoing the radial weight on coefficients -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


open Rank41.Slc

def strip (r : Radial n) : Words n →ₗ[ℂ] Words n :=
  LinearMap.pi fun k => (r.F.left k r.X)⁻¹ • LinearMap.proj k

theorem strip_apply (w : Words n) (k : Fin n) :
    strip r w k = (r.F.left k r.X)⁻¹ * w k := rfl

theorem strip_active (w : Words n) : active r.i r.j (strip r w) := by
  simp [active,strip_apply,show r.F.left r.i r.X = 0 from r.g.ax,
    show r.F.left r.j r.X = 0 from r.g.nx]

theorem strip_diag (M : Mat4) (w : Words n) :
    diag r.F M (strip r w) = r.scale M w := by
  funext k
  change _ * strip r w k = r.scale M w k
  rw [r.scale_apply,strip_apply,div_eq_mul_inv,mul_assoc]

theorem strip_raw (M : Mat4) (w : Words n) :
    raw r.F M (strip r w) = r.decode M w := by
  rw [raw,LinearMap.comp_apply,strip_diag]
  rfl

theorem strip_phys (two : r.I.card = 2) (B : Mat4) :
    strip r (send r.F r.X B) = ev r.F r.i r.j B := by
  change _ = record _ _ _ _
  rw [← divide_at r two]
  funext k
  change strip r _ k = r.F.left k r.X * ((r.F.left k r.X)⁻¹ * r.F.right k B)
  rw [strip_apply,send_apply,mul_left_comm]

theorem strip_pack (M B : Mat4) :
    strip r (send r.F M B) = diag r.F M (divide r B) := by
  funext k
  change strip r _ k = r.F.left k M * ((r.F.left k r.X)⁻¹ * r.F.right k B)
  rw [strip_apply,send_apply,mul_left_comm]

theorem raw_revert {M : Mat4} (m : OpenSlot r.F r.i r.j M)
    (two : r.I.card = 2) (w : Words n) :
    r.decode M (diag r.F r.X w) = raw r.F M w := by
  suffices h : r.scale M (diag r.F r.X w) = diag r.F M w by
    rw [decode,LinearMap.comp_apply,h]; rfl
  funext k
  change (r.F.left k M / r.F.left k r.X) * (r.F.left k r.X * w k) = r.F.left k M * w k
  by_cases e : r.F.left k r.X = 0
  · simp [r.covers two _ m.1 m.2 k e]
  rw [← mul_assoc,div_mul_cancel₀ _ e]

end Rank41.Twv

#print axioms Rank41.Twv.strip_phys
#print axioms Rank41.Twv.raw_revert
