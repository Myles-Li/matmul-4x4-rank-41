import StrongRadial
import MatchQuadratic
import PairGrid

/-! # Six first directions annihilating a two-plane -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Motion

def adjust : Mat4 →ₗ[ℂ] Mat4 :=
  LinearMap.id - r.A.smulRight (vecMulVec r.d r.y) - r.N.smulRight (vecMulVec r.e r.y)

theorem adjust_eq (M : Mat4) :
    r.adjust M = M - r.A M • vecMulVec r.d r.y - r.N M • vecMulVec r.e r.y := rfl

theorem adjust_A (M : Mat4) : r.A (r.adjust M) = 0 := by
  simp only [adjust_eq,map_sub,map_smul,smul_eq_mul,show r.A _ = 1 from r.g.ad,
    show r.A _ = 0 from r.g.ae,mul_one,mul_zero,sub_self]

theorem adjust_N (M : Mat4) : r.N (r.adjust M) = 0 := by
  simp only [adjust_eq,map_sub,map_smul,smul_eq_mul,show r.N _ = 0 from r.g.nd,
    show r.N _ = 1 from r.g.ne,mul_one,mul_zero,sub_zero,sub_self]

theorem adjust_mul (M B : Mat4) (h : vecMul r.y B = 0) : r.adjust M * B = M * B := by
  rw [adjust_eq,Matrix.sub_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
    vecMulVec_mul,vecMulVec_mul,h,vecMulVec_zero,vecMulVec_zero,smul_zero,smul_zero,
    sub_zero,sub_zero]

def surface (b : V) := r.adjust.comp (colOuter b)

theorem surface_apply (b a : V) : r.surface b a = r.adjust (vecMulVec a b) := rfl

theorem surface_sub (b c a : V) (t : ℂ) :
    r.surface (c - t • b) a = r.surface c a - t • r.surface b a := by
  rw [surface_apply,vecMulVec_sub,vecMulVec_smul,map_sub,map_smul]
  rfl

def panel (b : V) : T →ₗ[ℂ] Mat4 :=
  (r.surface b).coprod
    (((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight r.X).coprod
      ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight r.P))

theorem panel_apply (b : V) (u : T) :
    r.panel b u = r.surface b u.1 + (u.2.1 • r.X + u.2.2 • r.P) := rfl

theorem panel_off (g : r.Covered) (b : V) (t : T) :
    Respects r.F r.X (r.panel b t) := by
  apply g
  · rw [panel_apply,surface_apply,map_add,map_add,map_smul,map_smul,adjust_A,
      show r.A r.X = 0 from r.g.ax,show r.A r.P = 0 from r.pure.ap]
    simp
  · rw [panel_apply,surface_apply,map_add,map_add,map_smul,map_smul,adjust_N,
      show r.N r.X = 0 from r.g.nx,show r.N r.P = 0 from r.pure.np]
    simp

theorem surface_off (g : r.Covered) (b a : V) :
    Respects r.F r.X (r.surface b a) := g _ (r.adjust_A _) (r.adjust_N _)

theorem panel_mul (b : V) (t : T) (B : Mat4) (h : vecMul r.y B = 0) :
    r.panel b t * B = vecMulVec t.1 (vecMul b B) := by
  rw [panel_apply,surface_apply,Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,
    Matrix.smul_mul,adjust_mul _ _ _ h,vecMulVec_mul,vecMulVec_mul,vecMulVec_mul,h,
    vecMulVec_zero,vecMulVec_zero,smul_zero,smul_zero,add_zero,add_zero]

theorem surface_mul (b a : V) (B : Mat4) (h : vecMul r.y B = 0) :
    r.surface b a * B = vecMulVec a (vecMul b B) := by
  rw [surface_apply,adjust_mul _ _ _ h,vecMulVec_mul]

theorem panel_inj {b : V} (free : ∃ z, r.y ⬝ᵥ z = 0 ∧ b ⬝ᵥ z ≠ 0) :
    Function.Injective (r.panel b) := by
  obtain ⟨z,hz,nb⟩ := free
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,t,u⟩ e
  have eq := r.panel_mul b (a,t,u) (vecMulVec z r.x) (by rw [vecMul_vecMulVec,hz,zero_smul])
  rw [e,Matrix.zero_mul,vecMul_vecMulVec,eq_comm,vecMulVec_eq_zero] at eq
  have za : a = 0 := eq.resolve_right (smul_ne_zero nb r.g.toFrame.left_ne)
  subst a
  change r.surface b 0 + (t • r.X + u • r.P) = 0 at e
  rw [map_zero,zero_add] at e
  have v := congrArg (probe r.q) e
  rw [map_add,map_smul,map_smul,probe_outer,probe_outer,r.pure.qx,zero_smul,smul_zero,
    zero_add,map_zero] at v
  have zu := (smul_eq_zero.mp v).resolve_right (smul_ne_zero r.pure.qp r.g.toFrame.right_ne)
  subst u
  rw [zero_smul,add_zero] at e
  have zt := (smul_eq_zero.mp e).resolve_right
    (vecMulVec_ne_zero r.g.toFrame.left_ne r.g.toFrame.right_ne)
  subst t
  rfl

end Rank41.Radial

#print axioms Rank41.Radial.panel_mul
#print axioms Rank41.Radial.panel_inj
