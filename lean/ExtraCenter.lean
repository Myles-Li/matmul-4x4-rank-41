import ExtraFaceRows

/-! # Centering a first matrix at the radial input -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s)

def ratio : Mat4 →ₗ[ℂ] ℂ :=
  (p.c ⬝ᵥ r.x)⁻¹ • (dotLeft p.c).comp (atCol r.v)

def center : Mat4 →ₗ[ℂ] Mat4 := LinearMap.id - p.ratio.smulRight r.X

theorem center_at (M : Mat4) : p.center M = M - p.ratio M • r.X := rfl

theorem center_zero (t : Trial r s) (e : Eligible (entries r.A) (entries r.N)) {M : Mat4}
    {u : ℂ} (h : vecMul p.c M = u • r.y) :
    vecMul p.c (p.center M) = 0 := by
  have m : p.ratio M = (p.c ⬝ᵥ r.x)⁻¹ * u := by
    change (p.c ⬝ᵥ r.x)⁻¹ * (p.c ⬝ᵥ M *ᵥ r.v) = _
    rw [dotProduct_mulVec,h,smul_dotProduct,r.yv,smul_eq_mul,mul_one]
  rw [center_at,vecMul_sub,h,vecMul_smul,m,X,vecMul_vecMulVec,smul_smul,
    mul_comm _ (p.c ⬝ᵥ r.x),← mul_assoc,mul_inv_cancel₀ (p.hit t e),one_mul,sub_self]

def aim (b : V) : T →ₗ[ℂ] T :=
  LinearMap.id - (p.ratio.comp (r.panel b)).smulRight (slot 4)

theorem aim_at (b : V) (x : T) : p.aim b x = x - p.ratio (r.panel b x) • slot 4 := rfl

theorem aimed (b : V) (x : T) :
    r.panel b (p.aim b x) = p.center (r.panel b x) := by
  rw [aim_at,map_sub,map_smul,panel_four,center_at]

theorem pointed (t : Trial r s) (e : Eligible (entries r.A) (entries r.N))
    (x : T) (h : p.c ⬝ᵥ x.1 = 0) :
    vecMul p.c (r.panel b (p.aim b x)) = 0 := by
  rw [p.aimed]
  apply p.center_zero t e (u := p.c ⬝ᵥ rim r b x)
  rw [rim_eq,vecMul_add,vecMul_vecMulVec,vecMul_vecMulVec,h,zero_smul,add_zero]

theorem relative (t : Trial r s) (e : Eligible (entries r.A) (entries r.N))
    (η x : V) (h : p.c ⬝ᵥ x = 0) : p.center (r.surface η x) ∈ untouched r s.rest := by
  apply p.controls t e
  · rw [center_at,map_sub,surface_apply,r.adjust_A,map_smul,show r.A r.X = 0 from r.g.ax,
      smul_zero,sub_zero]
  · rw [center_at,map_sub,surface_apply,r.adjust_N,map_smul,show r.N r.X = 0 from r.g.nx,
      smul_zero,sub_zero]
  have k := p.pointed (b := η) t e (x,0,0) h
  rw [p.aimed] at k
  simpa only [panel_apply,zero_smul,zero_add,add_zero] using k

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.pointed
#print axioms Rank41.Extra.Face.relative
