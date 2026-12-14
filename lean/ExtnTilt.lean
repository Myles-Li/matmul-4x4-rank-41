import ExtnNoMany
import FourTests
import AffinePeak

/-! # Moving the radial column while keeping the full panel fixed -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

def Four (b : V) := ∀ a : V, r.A (vecMulVec a r.y) = 0 → r.N (vecMulVec a r.y) = 0 →
    r.A (vecMulVec a b) = 0 → r.N (vecMulVec a b) = 0 → a = 0

def rho (b : V) : T →ₗ[ℂ] V :=
  side.smulRight r.x + cross.smulRight r.p -
    ((r.A.comp (colOuter b)).comp head).smulRight r.d -
    ((r.N.comp (colOuter b)).comp head).smulRight r.e

def tilt (b : V) (t : ℂ) : T →ₗ[ℂ] V := head - t • rho r b

theorem tilt_apply (b : V) (t : ℂ) (x : T) :
    tilt r b t x = x.1 - t • rho r b x := rfl

theorem panel_split (b : V) (x : T) :
    r.panel b x = vecMulVec x.1 b + vecMulVec (rho r b x) r.y := by
  rw [r.panel_apply,r.surface_apply,r.adjust_eq]
  change _ = _ + vecMulVec (x.2.1 • r.x + x.2.2 • r.p -
    r.A (vecMulVec x.1 b) • r.d - r.N (vecMulVec x.1 b) • r.e) r.y
  rw [sub_vecMulVec,sub_vecMulVec,add_vecMulVec,smul_vecMulVec,smul_vecMulVec,smul_vecMulVec,
    smul_vecMulVec]
  unfold Radial.X Radial.P
  abel

theorem panel_tilt (b : V) {t : ℂ} {x : T} (hx : tilt r b t x = 0) :
    r.panel b x = vecMulVec (rho r b x) (r.y+t • b) := by
  rw [panel_split,show x.1 = t • rho r b x from sub_eq_zero.mp hx,
    smul_vecMulVec,vecMulVec_add,vecMulVec_smul,add_comm]

theorem off_tilt (b : V) {t : ℂ} {x : T} (hx : tilt r b t x = 0) :
    r.A (vecMulVec (rho r b x) (r.y+t • b)) = 0 ∧
    r.N (vecMulVec (rho r b x) (r.y+t • b)) = 0 := by
  rw [← panel_tilt _ _ hx,panel_apply,surface_apply]
  simp only [map_add,map_smul,adjust_A,adjust_N,show r.A r.X = 0 from r.g.ax,
    show r.N r.X = 0 from r.g.nx,show r.A r.P = 0 from r.pure.ap,show r.N r.P = 0 from r.pure.np,
    smul_zero,add_zero,and_self]

theorem tilt_onto (b : V) :
    ∀ᶠ t : ℂ in cofinite, Function.Surjective (tilt r b t) := by
  filter_upwards [affine_test head (rho r b) 0] with t h
  have u : Function.Surjective head := fun x => ⟨(x,0),rfl⟩
  rw [zero_smul,sub_zero,rk,LinearMap.range_eq_top.mpr u] at h
  exact LinearMap.range_eq_top.mp (Submodule.eq_of_le_of_finrank_le le_top h)

variable {r} {b : V}

theorem Four.separate (h : Four r b) {u : V} {s t : ℂ} (n : s ≠ t)
    (a : r.A (vecMulVec u (r.y+s • b)) = 0)
    (a' : r.A (vecMulVec u (r.y+t • b)) = 0)
    (d : r.N (vecMulVec u (r.y+s • b)) = 0)
    (d' : r.N (vecMulVec u (r.y+t • b)) = 0) : u = 0 := by
  simp only [vecMulVec_add,vecMulVec_smul,map_add,map_smul,smul_eq_mul] at a a' d d'
  have e : r.A (vecMulVec u b) = 0 := (mul_eq_zero.mp (show (s-t)*r.A (vecMulVec u b) = 0 by
    linear_combination a - a')).resolve_left (sub_ne_zero.mpr n)
  have f : r.N (vecMulVec u b) = 0 := (mul_eq_zero.mp (show (s-t)*r.N (vecMulVec u b) = 0 by
    linear_combination d - d')).resolve_left (sub_ne_zero.mpr n)
  exact h _ (by simpa [e] using a) (by simpa [f] using d) e f

theorem Four.direct (h : Four r b) (a : FreeRow r.y b) {s t u : ℂ}
    (st : s ≠ t) (tu : t ≠ u) (su : s ≠ u)
    {x y : T} (hx : tilt r b s x = 0) (hy : tilt r b t y = 0)
    (hz : tilt r b u (x+y) = 0) : x = 0 ∧ y = 0 := by
  have ex := off_tilt r b hx
  have ey := off_tilt r b hy
  rw [map_add,tilt_apply,tilt_apply,show x.1 = s • rho r b x from sub_eq_zero.mp hx,
    show y.1 = t • rho r b y from sub_eq_zero.mp hy,← sub_smul,← sub_smul] at hz
  have e : (s-u) • rho r b x = (u-t) • rho r b y := by
    rw [← neg_sub t u,neg_smul]
    exact eq_neg_of_add_eq_zero_left hz
  have z : (s-u) • rho r b x = 0 := by
    apply h.separate st
    · rw [smul_vecMulVec,map_smul,ex.1,smul_zero]
    · rw [e,smul_vecMulVec,map_smul,ey.1,smul_zero]
    · rw [smul_vecMulVec,map_smul,ex.2,smul_zero]
    rw [e,smul_vecMulVec,map_smul,ey.2,smul_zero]
  have p : rho r b x = 0 := (smul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr su)
  have q : rho r b y = 0 := (smul_eq_zero.mp (e.symm.trans z)).resolve_left (sub_ne_zero.mpr tu.symm)
  exact ⟨r.panel_inj a (by rw [panel_tilt _ _ hx,p,zero_vecMulVec,map_zero]),
    r.panel_inj a (by rw [panel_tilt _ _ hy,q,zero_vecMulVec,map_zero])⟩

end Rank41.Extn

#print axioms Rank41.Extn.Four.direct
