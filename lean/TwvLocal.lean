import TwvLoss

/-! # Extending a flat lift to the first slot -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


namespace Frame
variable (t : Frame r)

def R : Mat4 →ₗ[ℂ] r.pairSpace →ₗ[ℂ] V where
  toFun M := (probe (LinearMap.proj 0)).comp ((r.decode M).comp (t.lift unit0))
  map_add' M N := by
    apply LinearMap.ext
    intro u
    simp only [LinearMap.comp_apply,← r.readOut_apply,map_add,LinearMap.add_apply]
  map_smul' z M := by
    apply LinearMap.ext
    intro u
    simp only [LinearMap.comp_apply,← r.readOut_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply]

def ZeroCorrection := ∀ x a u, t.residual x a u = 0

theorem surface_R (f : t.ZeroCorrection) (c x : V) (u : r.pairSpace) :
    t.R (r.surface c x) u = t.rows c x u := by
  change probe (LinearMap.proj 0) (r.decode _ (t.lift unit0 u)) = _
  rw [t.output_identity,f,add_zero,probe_outer]
  simp [unit0]

theorem augmented (f : t.ZeroCorrection) {M : Mat4} (h : r.A M = 0) (k : r.N M = 0)
    (a : V) (u : r.pairSpace) : r.decode M (t.lift a u) = vecMulVec a (t.R M u) := by
  have adj : r.adjust M = M := by rw [r.adjust_eq,h,k,zero_smul,zero_smul,sub_zero,sub_zero]
  rw [← adj]
  change r.readOut _ _ = _
  clear adj h k
  induction M using Matrix.induction_on with
  | h_add X Y i j =>
    rw [map_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,i,j,vecMulVec_add]
  | h_std_basis i j c =>
    have e : Matrix.single i j c = c • vecMulVec (Pi.single i 1) (Pi.single j 1) := by
      rw [unit_outer,Matrix.smul_single,smul_eq_mul,mul_one]
    rw [e,map_smul,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
      ← r.surface_apply,r.readOut_apply,t.output_identity,t.surface_R f,f,add_zero,
      vecMulVec_smul]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.augmented
