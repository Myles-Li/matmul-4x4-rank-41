import TwvExchange

/-! # Extracting the row correction by the trace -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


theorem coord_sum (x : V) : ∑ i : Fin 4, x i • (Pi.single i 1 : V) = x := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem trace_sum (f : V →ₗ[ℂ] V) (x : V) :
    (5 : ℂ)⁻¹ • ∑ i : Fin 4, probe (LinearMap.proj i)
      (vecMulVec (Pi.single i 1) (f x) + vecMulVec x (f (Pi.single i 1))) = f x := by
  simp only [map_add,probe_outer,LinearMap.proj_apply,Pi.single_eq_same,one_smul,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,← map_smul,
    ← map_sum,coord_sum]
  rw [show (4 : ℕ) • f x + f x = (5 : ℂ) • f x by
    funext i; simp [Pi.smul_apply,nsmul_eq_mul]; ring,
    inv_smul_smul₀ (by norm_num)]

namespace Frame
variable (t : Frame r)

theorem K_add (x y a : V) (u : r.pairSpace) :
    t.K (x + y) a u = t.K x a u + t.K y a u := by
  rw [t.symm,t.symm x,t.symm y,t.K_eq,t.K_eq,t.K_eq,map_add,send_add,map_add]

theorem K_smul (x a : V) (z : ℂ) (u : r.pairSpace) :
    t.K (z • x) a u = z • t.K x a u := by
  rw [t.symm,t.symm x,t.K_eq,t.K_eq,map_smul,send_smul,map_smul]

def H (x : V) : r.pairSpace →ₗ[ℂ] V :=
  (5 : ℂ)⁻¹ • ∑ i : Fin 4,
    (probe (LinearMap.proj i)).comp (t.K x (Pi.single i 1))

theorem H_eq (x : V) (u : r.pairSpace) :
    t.H x u = (5 : ℂ)⁻¹ • ∑ i : Fin 4, probe (LinearMap.proj i)
      (t.K x (Pi.single i 1) u) := by
  simp only [H,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply]

theorem G_add (c x y : V) (u : r.pairSpace) :
    t.G c (x+y) u = t.G c x u + t.G c y u := by
  apply r.xinj
  rw [map_add,(t.decode_diff _ _ _).2,(t.decode_diff _ _ _).2,(t.decode_diff _ _ _).2,
    t.diff_eq,t.diff_eq,t.diff_eq,map_add,map_add,send_add,send_add]
  abel

theorem G_smul (c x : V) (z : ℂ) (u : r.pairSpace) :
    t.G c (z • x) u = z • t.G c x u := by
  apply r.xinj
  rw [map_smul,(t.decode_diff _ _ _).2,(t.decode_diff _ _ _).2,t.diff_eq,t.diff_eq,
    map_smul,map_smul,send_smul,send_smul,smul_sub]

theorem H_add (x y : V) (u : r.pairSpace) :
    t.H (x+y) u = t.H x u + t.H y u := by
  simp only [H_eq,t.K_add,map_add,Finset.sum_add_distrib,smul_add]

theorem H_smul (x : V) (z : ℂ) (u : r.pairSpace) :
    t.H (z • x) u = z • t.H x u := by
  simp only [H_eq,t.K_smul,map_smul,← Finset.smul_sum]
  rw [smul_comm]

def gapRow (c d : V) (u : r.pairSpace) : V →ₗ[ℂ] V where
  toFun x := t.gap c d x u
  map_add' x y := by
    simp only [gap_eq,t.G_add,vecMul_add]
    abel
  map_smul' z x := by simp only [gap_eq,t.G_smul,vecMul_smul,smul_sub,RingHom.id_apply]

theorem H_comm (c d x : V) (u : r.pairSpace) :
    t.H x (t.comm c d u) = t.gap c d x u := by
  rw [t.H_eq]
  simp only [t.comm_shape]
  exact trace_sum (t.gapRow c d u) x

def residual (x a : V) : r.pairSpace →ₗ[ℂ] Mat4 :=
  t.K x a - (rowOuter a).comp (t.H x) - (rowOuter x).comp (t.H a)

theorem residual_eq (x a : V) (u : r.pairSpace) :
    t.residual x a u = t.K x a u - vecMulVec a (t.H x u) - vecMulVec x (t.H a u) := rfl

theorem residual_comm (x a c d : V) (u : r.pairSpace) :
    t.residual x a (t.comm c d u) = 0 := by
  rw [t.residual_eq,t.comm_shape,t.H_comm,t.H_comm]
  abel

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.H_comm
#print axioms Rank41.Twv.Frame.residual_comm
