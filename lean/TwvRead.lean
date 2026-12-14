import TwvForm

/-! # The corrected row map -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem from_surface {Z : Type} [AddCommMonoid Z] [Module ℂ Z] (f g : Mat4 →ₗ[ℂ] Z)
    (eq : ∀ c x, f (r.surface c x) = g (r.surface c x)) {M : Mat4}
    (h : OpenSlot r.F r.i r.j M) : f M = g M := by
  have a : r.adjust M = M := by
    rw [r.adjust_eq,show r.A M = 0 from h.1,show r.N M = 0 from h.2,
      zero_smul,zero_smul,sub_zero,sub_zero]
  rw [← a]
  clear a h
  induction M using Matrix.induction_on with
  | h_add X Y i j => rw [map_add,map_add,map_add,i,j]
  | h_std_basis i j c =>
    have e : Matrix.single i j c = c • vecMulVec (Pi.single i 1) (Pi.single j 1) := by
      rw [unit_outer,Matrix.smul_single,smul_eq_mul,mul_one]
    rw [e,map_smul,map_smul,map_smul,← r.surface_apply,eq]

namespace Frame
variable (t : Frame r)

def coreRow : Mat4 →ₗ[ℂ] r.pairSpace →ₗ[ℂ] V where
  toFun M := t.R M - (probe (LinearMap.proj 0)).comp
    ((t.corr.flip unit0).flip M)
  map_add' M N := by
    apply LinearMap.ext
    intro u
    simp only [map_add,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,
      LinearMap.flip_apply]
    abel
  map_smul' s M := by
    apply LinearMap.ext
    intro u
    simp only [map_smul,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.comp_apply,
      LinearMap.flip_apply,smul_sub,RingHom.id_apply]

theorem core_eq (M : Mat4) (u : r.pairSpace) :
    t.coreRow M u = probe (LinearMap.proj 0)
      (r.decode M (t.lift unit0 u) - t.corr u unit0 M) := by
  rw [map_sub]
  rfl

theorem core_surface (c x : V) (u : r.pairSpace) :
    t.coreRow (r.surface c x) u = t.rows c x u := by
  rw [t.core_eq,t.output_identity,t.corr_surface,add_sub_cancel_right,probe_outer]
  simp [unit0]

theorem core_y (x : V) (u : r.pairSpace) :
    t.coreRow (vecMulVec x r.y) u = t.R (vecMulVec x r.y) u := by
  rw [t.core_eq,t.corr_y,sub_zero]
  rfl

theorem core_decode {M : Mat4} (h : OpenSlot r.F r.i r.j M) (a : V) (u : r.pairSpace) :
    r.decode M (t.lift a u) = vecMulVec a (t.coreRow M u) + t.corr u a M := by
  let f : Mat4 →ₗ[ℂ] Mat4 := r.readOut.flip (t.lift a u)
  let g := (rowOuter a).comp (t.coreRow.flip u) + t.corr u a
  refine from_surface (r := r) f g ?_ h
  intro c x
  change r.decode _ _ = vecMulVec a (t.coreRow _ u) + _
  rw [t.output_identity,t.core_surface,t.corr_surface]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.core_decode
