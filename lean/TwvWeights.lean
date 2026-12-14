import TwvForty

/-! # Recovering arrays from the active label weights -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


def filterWord (s : Words n) : Words n →ₗ[ℂ] Words n :=
  LinearMap.pi fun i => s i • LinearMap.proj i

theorem filter_eq (s w : Words n) (i : Fin n) : filterWord s w i = s i * w i := rfl

def normalRead (r : Radial n) : Mat4 →ₗ[ℂ] Words n :=
  LinearMap.pi fun i => (r.F.left i r.X)⁻¹ • r.F.left i

theorem normal_eq (r : Radial n) (M : Mat4) (i : Fin n) :
    normalRead r M i = r.F.left i M / r.F.left i r.X := by
  rw [div_eq_mul_inv,mul_comm]
  rfl

def doubled (r : Radial n) (N : Mat4) : Mat4 →ₗ[ℂ] Words n :=
  (filterWord (normalRead r N)).comp (normalRead r)

theorem doubled_eq (r : Radial n) (M N : Mat4) (w : Words n) :
    filterWord (doubled r N M) w = r.scale N (r.scale M w) := by
  funext i
  rw [filter_eq,doubled,LinearMap.comp_apply,filter_eq,normal_eq,normal_eq,
    scale_apply,scale_apply,mul_assoc]

theorem doubled_mem (r : Radial n) (M N : Mat4) :
    doubled r N M ∈ supportedOff r.I := by
  apply (off_iff _ _).mpr
  intro i hi
  rw [doubled,LinearMap.comp_apply,filter_eq,normal_eq,r.silent _ hi,div_zero,zero_mul]

def assemble (G : V →ₗ[ℂ] Mat4) : ArraySpace where
  toFun v := LinearMap.toMatrix' ((atCol v).comp G)
  map_add' u v := by
    apply Matrix.mulVec_injective
    funext h
    rw [add_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,
      LinearMap.toMatrix'_mulVec]
    exact mulVec_add (G h) u v
  map_smul' a v := by
    apply Matrix.mulVec_injective
    funext h
    rw [smul_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
    exact mulVec_smul (G h) a v

theorem assemble_eq (G : V →ₗ[ℂ] Mat4) (x v : V) :
    assemble G x *ᵥ v = G v *ᵥ x := LinearMap.toMatrix'_mulVec _ _

namespace Basis
variable (b : Basis r)

def recoverAt (s : Words n) : V →ₗ[ℂ] Mat4 :=
  (out r.F).comp ((filterWord s).comp (b.toFrame.w.comp b.p.toLinearMap))

def recoverAll : Words n →ₗ[ℂ] ArraySpace where
  toFun s := assemble (b.recoverAt s)
  map_add' s t := by
    apply LinearMap.ext
    intro x
    apply Matrix.mulVec_injective
    funext v
    have e (w : Words n) : filterWord (s + t) w = filterWord s w + filterWord t w := by
      funext i; simp [filter_eq,add_mul]
    simp only [LinearMap.add_apply,add_mulVec,assemble_eq,recoverAt,LinearMap.comp_apply,
      e,map_add]
  map_smul' a s := by
    apply LinearMap.ext
    intro x
    apply Matrix.mulVec_injective
    funext v
    have e (w : Words n) : filterWord (a • s) w = a • filterWord s w := by
      funext i; simp [filter_eq,mul_assoc]
    simp only [LinearMap.smul_apply,smul_mulVec,assemble_eq,recoverAt,LinearMap.comp_apply,
      e,map_smul,RingHom.id_apply]

end Basis

end Rank41.Twv

#print axioms Rank41.Twv.doubled_eq
#print axioms Rank41.Twv.Basis.recoverAll
