import Acceptable

/-! # Changing the basis of a radial plane -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


/-- A change of the first member of the basis of the radial plane. -/
structure Turn (r' : Radial n) (t : ℂ) : Prop where
  F : r'.F = r.F
  i : r'.i = r.i
  j : r'.j = r.j
  x : r'.x = step r.x r.p t
  y : r'.y = r.y
  p : r'.p = r.p
  I : r'.I = r.I

theorem adapted_form (t : ℂ) :
    ∃ q, Pure r.A r.N (step r.x r.p t) r.y r.d r.e r.p q := by
  let x := step r.x r.p t
  have a : r.A (vecMulVec x r.y) = 0 := by
    simp only [x,step,add_vecMulVec,smul_vecMulVec,map_add,map_smul,r.g.ax,r.pure.ap,
      smul_zero,add_zero]
  have b : r.N (vecMulVec x r.y) = 0 := by
    simp only [x,step,add_vecMulVec,smul_vecMulVec,map_add,map_smul,r.g.nx,r.pure.np,
      smul_zero,add_zero]
  let f := evalCol r.A r.c
  let h := f x • r.q - r.q x • f
  have hx : h x = 0 := by simp [h,mul_comm]
  have hp : h r.p ≠ 0 := by
    have k : f r.x ≠ 0 := r.g.step
    change f (r.x + t • r.p) * r.q r.p - r.q (r.x + t • r.p) * f r.p ≠ 0
    rw [map_add,map_add,map_smul,map_smul,r.pure.qx,smul_eq_mul,smul_eq_mul]
    convert mul_ne_zero k r.pure.qp using 1
    ring

  let q := h - h r.d • evalCol r.A r.y - h r.e • evalCol r.N r.y
  refine ⟨q,r.pure.ap,r.pure.np,?_,?_,?_,?_⟩
  · change q x = 0
    simp only [q,LinearMap.sub_apply,LinearMap.smul_apply,evalCol_apply,a,b,hx,smul_zero,sub_zero]
  · simp [q,r.g.ad,r.g.nd]
  · simp [q,r.g.ae,r.g.ne]
  · simpa only [q,LinearMap.sub_apply,LinearMap.smul_apply,evalCol_apply,r.pure.ap,
      r.pure.np,smul_zero,sub_zero] using hp

theorem turn_available (r : Radial 40) (g : r.Selected) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∃ r', r.Turn r' t ∧ r'.Selected := by
  let x := step r.x r.p
  have row : ∀ᶠ t in 𝓝 (0 : ℂ), Full (evalRow r.A (x t)) (evalRow r.N (x t)) := by
    apply Full.along
    · simpa only [x,step_zero] using g.strong.row
    · exact fun _ => cont_outer _ (cont_step _ _) continuous_const
    · exact fun _ => cont_outer _ (cont_step _ _) continuous_const
  have k : r.A (vecMulVec (x 0) r.c) ≠ 0 := by rw [show x 0 = _ from step_zero _ _]; exact r.g.step
  have m := persistent r.F (cont_step r.x r.p) (continuous_const (y := r.y))
  rw [step_zero] at m
  filter_upwards [row,m,(cont_outer r.A (cont_step r.x r.p) continuous_const).continuousAt.eventually_ne k]
    with t rowt stay ne
  have a : r.A (vecMulVec (x t) r.y) = 0 := by
    simp only [x,step,add_vecMulVec,smul_vecMulVec,map_add,map_smul,r.g.ax,r.pure.ap,
      smul_zero,add_zero]
  have b : r.N (vecMulVec (x t) r.y) = 0 := by
    simp only [x,step,add_vecMulVec,smul_vecMulVec,map_add,map_smul,r.g.nx,r.pure.np,
      smul_zero,add_zero]
  have z : zeros r.F (vecMulVec (x t) r.y) = r.I := by
    ext i
    rw [mem_zeros,mem_zeros]
    exact ⟨fun h => Classical.byContradiction fun p => stay (a := Sum.inl i) p h,fun h => g.strong.cov _ a b i h⟩
  have j : GeneralPoint r.F r.i r.j (x t) r.y r.d r.e r.c := by
    refine ⟨⟨a,b,r.g.ad,r.g.nd,r.g.ae,r.g.ne,ne⟩,r.g.detects,?_⟩
    intro a b ha hb i hi
    exact g.strong.cov _ ha hb i (Classical.byContradiction fun p => stay (a := Sum.inl i) p hi)
  obtain ⟨q,p⟩ := r.adapted_form t
  let s : Radial 40 := ⟨r.F,r.correct,r.i,r.j,x t,r.y,r.d,r.e,r.c,j,r.p,q,p,r.v,r.yv,
    active_output r.correct j rowt⟩
  exact ⟨s,⟨rfl,rfl,rfl,rfl,rfl,rfl,z⟩,g.move_to rfl rfl rfl g.here rowt z⟩

end Rank41.Radial

#print axioms Rank41.Radial.adapted_form
#print axioms Rank41.Radial.turn_available
