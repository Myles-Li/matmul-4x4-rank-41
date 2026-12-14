import CommuteSides

/-! # Five independent motions at a fixed visible column -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


abbrev FiveScalars := ℂ × ℂ × ℂ × ℂ × ℂ

def fiveMoves (s u : Radial n) (w : V) : FiveScalars →ₗ[ℂ] Mat4 where
  toFun k := k.1 • s.X + k.2.1 • s.P + k.2.2.1 • r.onTangent r.p 0 +
    k.2.2.2.1 • r.onTangent (r.move w) w + k.2.2.2.2 • u.onTangent u.p 0
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' c a := by simp [smul_add,smul_smul]

theorem single_separate (q : V →ₗ[ℂ] ℂ) {x p : V} (hx : q x = 0)
    (hp : q p ≠ 0) (nx : x ≠ 0) {a b : ℂ} (e : a • x + b • p = 0) :
    a = 0 ∧ b = 0 := by
  have k := congrArg q e
  simp only [map_add,map_smul,hx,mul_zero,zero_add,map_zero,smul_eq_mul] at k
  have z := (mul_eq_zero.mp k).resolve_right hp
  rw [z,zero_smul,add_zero] at e
  exact ⟨(smul_eq_zero.mp e).resolve_right nx,z⟩

set_option maxHeartbeats 800000 in
theorem five_injective {s u : Radial n} (a : s.x = r.y) (b : s.y = r.x) (c : u.x = r.x)
    (h : s.q u.y ≠ 0) {w : V} (hw : r.scoreN w = 1) :
    Function.Injective (r.fiveMoves s u w) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨d,e,f,g,k⟩ eq
  change d • s.X + e • s.P + f • r.onTangent r.p 0 + g • r.onTangent (r.move w) w +
    k • u.onTangent u.p 0 = 0 at eq
  simp only [X,P,b,a,onTangent,zero_vecMulVec,add_zero] at eq
  have l := congrArg (probe s.q) eq
  simp only [map_add,map_smul,probe_outer,← a,s.pure.qx,zero_smul,smul_zero,zero_add,
    add_zero,smul_smul,map_zero,← add_smul,← c] at l
  obtain ⟨m,t⟩ := single_separate _ u.pure.qx u.pure.qp u.g.toFrame.left_ne l
  have zk := (mul_eq_zero.mp t).resolve_right h
  subst k
  have y := congrArg (probe (dotLeft r.v)) eq
  have vy : dotLeft r.v r.y = 1 := (dotProduct_comm _ _).trans r.yv
  simp only [map_add,map_smul,probe_outer,vy,one_smul,zero_smul,add_zero,map_zero] at y
  have z := congrArg r.obsN y
  simp only [map_add,map_smul,r.obsN_x,r.obsN_p,r.move_obsN,hw,map_zero,mul_zero,
    zero_add,add_zero,smul_eq_mul,mul_neg,mul_one,neg_eq_zero] at z
  subst g
  rw [zero_mul,add_zero] at m
  have ze := (mul_eq_zero.mp m).resolve_right s.pure.qp
  subst e
  simp only [zero_smul,add_zero] at y
  obtain ⟨zd,zf⟩ := single_separate _ r.pure.qx r.pure.qp r.g.toFrame.left_ne y
  subst d f
  rfl

theorem five_large {s u : Radial n} (a : s.x = r.y) (b : s.y = r.x) (c : u.x = r.x)
    (h : s.q u.y ≠ 0) {w : V} (hw : r.scoreN w = 1)
    (D : Submodule ℂ Mat4) (x : s.X ∈ D) (p : s.P ∈ D)
    (i : r.onTangent r.p 0 ∈ D) (j : r.onTangent (r.move w) w ∈ D)
    (l : u.onTangent u.p 0 ∈ D) : 5 ≤ finrank ℂ D := by
  have m : LinearMap.range (r.fiveMoves s u w) ≤ D := by
    rintro _ ⟨⟨d,e,f,g,k⟩,rfl⟩
    exact D.add_mem (D.add_mem (D.add_mem (D.add_mem (D.smul_mem d x) (D.smul_mem e p))
      (D.smul_mem f i)) (D.smul_mem g j)) (D.smul_mem k l)
  have q := Submodule.finrank_mono m
  rw [LinearMap.finrank_range_of_inj (r.five_injective a b c h hw)] at q
  simpa only [FiveScalars,finrank_prod,finrank_self] using q

end Rank41.Radial

#print axioms Rank41.Radial.five_large
