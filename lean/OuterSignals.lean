import OuterBudget
import TwoMap

/-! # Signals of a tangent direction and their physical representatives -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Filter Motion


variable {ι : Type} [Fintype ι] {G : Square ℂ ι} {D : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y : V}

variable (G x y)

abbrev Space := LinearMap.range (obstacle G x y)

def pulse (e : V) (B : Mat4) : V →ₗ[ℂ] Word ℂ ι :=
  (pack G B).comp (colOuter e)

variable {G x y} {e : V} {B C : Mat4}

def Fits (G : Square ℂ ι) (_x y e : V) (B : Mat4) :=
  ∀ u : V, ∃ w : V, out G (pulse G e B u) = vecMulVec w y

theorem Point.pure (_p : Point G D T x y) (c : CorrectOn G T)
    (a : e ⬝ᵥ x = 0) {v : V} (hv : v ∈ fiber T x) : Fits G x y e (vecMulVec x v) := by
  intro u
  refine ⟨0,?_⟩
  change G.eval (vecMulVec u e) (vecMulVec x v) = _
  rw [c (vecMulVec x v) hv,mul_vecMulVec,outer_apply,a,zero_smul,zero_vecMulVec,zero_vecMulVec]

theorem cross_pulse (c : CorrectOn G T) {z d : V} (b : vecMulVec z y - vecMulVec x d ∈ T)
    (a : e ⬝ᵥ x = 0) (l : e ⬝ᵥ z = 1) (u : V) :
    out G (pulse G e (vecMulVec z y - vecMulVec x d) u) = vecMulVec u y := by
  change G.eval (vecMulVec u e) _ = _
  rw [c _ b,Matrix.mul_sub,mul_vecMulVec,mul_vecMulVec,outer_apply,outer_apply,
    a,l,zero_smul,one_smul,zero_vecMulVec,sub_zero]

theorem Point.reduce (p : Point G D T x y) (c : CorrectOn G T) (f : Fits G x y e B)
    (u : V) : reduced G x y (pulse G e B u) ∈ Space G x y := by
  obtain ⟨d,hd⟩ := normalized_dot p.nx
  obtain ⟨w,hw⟩ := f u
  let M := vecMulVec w d
  let v := Xword G x y M
  have a : out G v = vecMulVec w y := by
    change G.eval (vecMulVec w d) (vecMulVec x y) = _
    rw [c (vecMulVec x y) p.row,mul_vecMulVec,outer_apply,dotProduct_comm,hd,one_smul]
  have mem : pulse G e B u - v ∈ LinearMap.ker (out G) := by
    rw [LinearMap.mem_ker,map_sub,hw,a,sub_self]
  have z : reduced G x y v = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨M,rfl⟩
  exact ⟨⟨_,mem⟩,by change reduced G x y (_ - v) = _; rw [map_sub,z,sub_zero]⟩

def Point.signal (p : Point G D T x y) (c : CorrectOn G T) (f : Fits G x y e B) :
    V →ₗ[ℂ] Space G x y := ((reduced G x y).comp (pulse G e B)).codRestrict _
      (p.reduce c f)

theorem Point.clear (p : Point G D T x y) (c : CorrectOn G T)
    {w : Word ℂ ι} (eq : reduced G x y w = 0) {u : V}
    (result : out G w = vecMulVec u y) :
    ∃ M : Mat4, Xword G x y M = w ∧ M *ᵥ x = u := by
  obtain ⟨M,rfl⟩ := (Submodule.Quotient.mk_eq_zero _).mp eq
  refine ⟨M,rfl,?_⟩
  change G.eval M (vecMulVec x y) = _ at result
  rw [c (vecMulVec x y) p.row,mul_vecMulVec] at result
  exact sub_eq_zero.mp ((vecMulVec_eq_zero.mp
    (by rw [sub_vecMulVec,result,sub_self] : vecMulVec (M *ᵥ x - u) y = 0)).resolve_right p.ny)

theorem clear_pure (c : CorrectOn G T) (a : e ⬝ᵥ x = 0)
    {v : V} (hv : v ∈ fiber T x) (u : V) :
    out G (pulse G e (vecMulVec x v) u) = 0 := by
  change G.eval (vecMulVec u e) (vecMulVec x v) = _
  rw [c (vecMulVec x v) hv,mul_vecMulVec,outer_apply,a,zero_smul,zero_vecMulVec]

end Rank41.Restriction

#print axioms Rank41.Restriction.Point.clear
#print axioms Rank41.Restriction.cross_pulse
