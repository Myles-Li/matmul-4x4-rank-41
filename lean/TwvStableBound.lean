import TwvStableSeed
import TwvSynthesis

/-! # The rows of the stable system depend on at least six variables -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}

namespace Frame
variable (t : Frame r)

def fixedKernel := firstSlot r ⊓ LinearMap.ker t.projectionRows

theorem row_recover (two : r.I.card = 2) {u : r.pairSpace} (s : t.Stable) (k : u ∈ LinearMap.ker t.res)
    {M : Mat4} (m : M ∈ t.fixedKernel)
    (v : ∀ i, t.A (vecMul (Pi.single i 1) M) u = 0) :
    send r.F M u.val = 0 := by
  have a : t.phys (t.coreRow M) u = 0 := by
    apply Matrix.vecMul_injective
    funext c
    change vecMul c (t.phys (t.coreRow M) u) = vecMul c (0 : Mat4)
    rw [t.phys_row,vecMul_zero]
    apply t.invisible m.2
    rw [(t.stable_null two (t.stable_iff.mp s)).1]
    exact s u k c
  have b : t.spin u M = 0 := by
    have l := product_sum (1 : Mat4) M
    rw [Matrix.one_mul] at l
    rw [← l,map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [t.spin_outer,v,map_zero]
  rw [t.core_word (first_iff.mp m.1),a,b,map_zero,add_zero]

theorem visible_size (two : r.I.card = 2) (s : t.Stable) (p : 0 < finrank ℂ (LinearMap.ker t.res))
    (no : ¬ r.HasPair) : finrank ℂ t.fixedKernel ≤ 9 := by
  obtain ⟨u,k,d,f⟩ := t.stable_seed s p no
  let A := t.A.flip u
  let : AddCommGroup (LinearMap.range A) := Module.addCommMonoidToAddCommGroup ℂ
  let L : t.fixedKernel →ₗ[ℂ] Fin 4 → LinearMap.range A :=
    LinearMap.pi fun i => A.rangeRestrict.comp
      ((atRow (Pi.single i 1)).domRestrict t.fixedKernel)
  have j : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M z
    exact Subtype.ext (f M.val M.property.1 (t.row_recover two s k M.property
      (fun i => congrArg Subtype.val (congrFun z i))))
  apply (LinearMap.finrank_le_finrank_of_injective j).trans
  have l : finrank ℂ (Fin 4 → LinearMap.range A) = 4 * finrank ℂ (LinearMap.range A) := by
    simp [Module.finrank_pi_fintype]
  rw [l]
  exact (Nat.mul_le_mul_left 4 d).trans (by decide)

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.visible_size
