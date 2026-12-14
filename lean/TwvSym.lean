import TwvRows

/-! # Symmetric trace-free bilinear correction -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}

namespace Frame
variable (t : Frame r)


theorem res_swap (x a : V) (u : r.pairSpace) :
    t.residual x a u = t.residual a x u := by
  rw [t.residual_eq,t.residual_eq,t.symm]
  abel

theorem res_add (x y a : V) (u : r.pairSpace) :
    t.residual (x + y) a u = t.residual x a u + t.residual y a u := by
  rw [t.residual_eq,t.residual_eq,t.residual_eq,t.K_add,t.H_add,
    add_vecMulVec,vecMulVec_add]
  abel

theorem res_smul (x a : V) (s : ℂ) (u : r.pairSpace) :
    t.residual (s • x) a u = s • t.residual x a u := by
  rw [t.residual_eq,t.residual_eq,t.K_smul,t.H_smul,smul_vecMulVec,vecMulVec_smul,
    smul_sub,smul_sub]

def res : r.pairSpace →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] Mat4 where
  toFun u :=
    { toFun := fun x =>
        { toFun := fun a => t.residual x a u
          map_add' := fun a b => by rw [t.res_swap,t.res_add,t.res_swap a,t.res_swap b]
          map_smul' := fun c a => by rw [t.res_swap,t.res_smul,t.res_swap a]; rfl }
      map_add' := fun x y => LinearMap.ext fun a => t.res_add x y a u
      map_smul' := fun c x => LinearMap.ext fun a => t.res_smul x a c u }
  map_add' u v := LinearMap.ext fun x => LinearMap.ext fun a => map_add (t.residual x a) u v
  map_smul' c u := LinearMap.ext fun x => LinearMap.ext fun a => map_smul (t.residual x a) c u

theorem res_eq (x a : V) (u : r.pairSpace) : t.res u x a = t.residual x a u := rfl

theorem res_trace (x : V) (u : r.pairSpace) :
    (∑ i : Fin 4, probe (LinearMap.proj i) (t.residual x (Pi.single i 1) u)) = 0 := by
  let f : V →ₗ[ℂ] V :=
    { toFun := fun a => t.H a u
      map_add' := fun a b => t.H_add a b u
      map_smul' := fun c a => t.H_smul a c u }
  suffices h : (5 : ℂ)⁻¹ • (∑ i : Fin 4, probe (LinearMap.proj i)
      (t.residual x (Pi.single i 1) u)) = 0 by
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  simp only [residual_eq,sub_sub,map_sub,Finset.sum_sub_distrib,smul_sub,← H_eq]
  exact sub_eq_zero.mpr (trace_sum f x).symm

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.res_trace
