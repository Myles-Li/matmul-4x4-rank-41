import TwvSym
import TwvSpread

/-! # Extending the correction to all matrices -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}

namespace Frame
variable (t : Frame r)


def corr : r.pairSpace →ₗ[ℂ] Form where
  toFun u :=
    { toFun := fun a =>
        { toFun := fun M => ∑ k : Fin 4, t.res (t.A (Pi.single k 1) u) (M *ᵥ Pi.single k 1) a
          map_add' := by intros; simp only [add_mulVec,map_add,LinearMap.add_apply,
            Finset.sum_add_distrib]
          map_smul' := by intros; simp only [smul_mulVec,map_smul,LinearMap.smul_apply,
            Finset.smul_sum,RingHom.id_apply] }
      map_add' := by intros; apply LinearMap.ext; intro; simp only [map_add,
        LinearMap.add_apply,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_add_distrib]
      map_smul' := by intros; apply LinearMap.ext; intro; simp only [map_smul,
        LinearMap.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,Finset.smul_sum,RingHom.id_apply] }
  map_add' := by
    intros
    apply LinearMap.ext
    intro
    apply LinearMap.ext
    intro
    simp only [map_add,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,Finset.sum_add_distrib]
  map_smul' := by
    intros
    apply LinearMap.ext
    intro
    apply LinearMap.ext
    intro
    simp only [map_smul,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,Finset.smul_sum,
      RingHom.id_apply]

theorem corr_outer (u : r.pairSpace) (a x c : V) :
    t.corr u a (vecMulVec x c) = t.residual x a (t.A c u) := by
  let f := (t.residual x a).comp (t.A.flip u)
  have eq := congrArg f (coord_sum c)
  rw [map_sum] at eq
  simp only [corr,LinearMap.coe_mk,AddHom.coe_mk,outer_apply,dotProduct_single,mul_one,
    res_eq,res_smul]
  simpa only [map_smul,f,LinearMap.comp_apply,LinearMap.flip_apply] using eq

theorem corr_y (u : r.pairSpace) (a x : V) :
    t.corr u a (vecMulVec x r.y) = 0 := by
  rw [t.corr_outer,t.read_y,map_zero]

theorem corr_surface (u : r.pairSpace) (a x c : V) :
    t.corr u a (r.surface c x) = t.residual x a (t.A c u) := by
  rw [r.surface_apply,r.adjust_eq,map_sub,map_sub,map_smul,map_smul,t.corr_y,t.corr_y,
    smul_zero,smul_zero,sub_zero,sub_zero,t.corr_outer]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.corr_outer
#print axioms Rank41.Twv.Frame.corr_y
