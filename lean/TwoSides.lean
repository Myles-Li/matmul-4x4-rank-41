import CarryMotion

/-! # Physical transfers on two tangent spaces -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


/-- One mixed tangent and one radial tangent, viewed in the reflected input. -/
structure Side (s : Radial n) (C : Mat4) (w : V) : Prop where
  same : s.y = r.x
  radial : Respects s.F s.X (r.onTangent r.p 0)
  mixed : Respects s.F s.X (r.onTangent (r.move w) w)
  left : ∃ D, s.LiftsTo C (r.onTangent r.p 0) D
  right : ∃ D, s.LiftsTo C (r.onTangent (r.move w) w) D
  killP : r.onTangent r.p 0 * C = 0
  killW : r.onTangent (r.move w) w * C = 0

variable {r s u v : Radial n} {w z : V} {p : V × V} {t a : ℂ}

theorem onTangent_zero (r : Radial n) (c : r.x ⬝ᵥ z = 0) (d : r.p ⬝ᵥ z = 0)
    (b : r.move w ⬝ᵥ z = 0) (h : V) :
    r.onTangent r.p 0 * vecMulVec z h = 0 ∧
    r.onTangent (r.move w) w * vecMulVec z h = 0 := by
  simp only [onTangent,Matrix.add_mul,vecMulVec_mul,vecMul_vecMulVec,c,d,b,zero_smul,
    vecMulVec_zero,add_zero,and_self]

theorem on_axis_dots (r : Radial n) (i : r.score w = -a) (j : r.scoreN w = 1)
    (m : z ∈ ray (r.axis a)) :
    r.x ⬝ᵥ z = 0 ∧ r.p ⬝ᵥ z = 0 ∧ r.move w ⬝ᵥ z = 0 := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp m
  have e : r.obs (r.move w) = -r.score w := by
    apply eq_neg_of_add_eq_zero_left
    have h := (r.dir_allowed w).1
    rw [Radial.dir,tangent,map_add] at h
    exact h
  simp [dotProduct_smul,r.axis_dot,e,r.move_obsN,i,j,r.obs_x,r.obs_p,r.obsN_x,r.obsN_p]

theorem Mirror.make_side (m : r.Mirror s)
    (i : r.score w = -a) (j : r.scoreN w = 1) (h : z ∈ ray (r.axis a))
    (l : p ∈ r.transmitting s z w) : r.Side s (vecMulVec z p.1) w := by
  obtain ⟨_,⟨D,d⟩,⟨E,e⟩⟩ := l
  obtain ⟨b,c,f⟩ := r.on_axis_dots i j h
  obtain ⟨k,q⟩ := r.onTangent_zero b c f p.1
  refine ⟨m.sy,?_,?_,⟨D,?_⟩,⟨E,?_⟩,k,q⟩
  · rw [← onTangent_P]
    exact m.keep (r.g.pure_respects r.pure)
  · rw [← onTangent_dir]
    exact m.keep (r.dir_kept w)
  · rw [← onTangent_P]
    exact d
  · rw [← onTangent_dir]
    exact e

theorem Side.carried (l : r.Side v (vecMulVec z (shear t p).1) w)
    (k : s.Turn v t) (e : p ∈ s.rowPairAt z) (i : r.score w = -a)
    (j : r.scoreN w = 1) (h : z ∈ ray (r.axis a)) :
    r.Side s (vecMulVec z p.1) w := by
  obtain ⟨D,d⟩ := l.left
  obtain ⟨E,b⟩ := l.right
  obtain ⟨m,n,f⟩ := r.on_axis_dots i j h
  obtain ⟨o,q⟩ := r.onTangent_zero m n f p.1
  exact ⟨k.y.symm.trans l.same,k.kept l.radial,k.kept l.mixed,
    ⟨D,k.carry e d l.radial⟩,⟨E,k.carry e b l.mixed⟩,o,q⟩

end Rank41.Radial

#print axioms Rank41.Radial.Mirror.make_side
#print axioms Rank41.Radial.Side.carried
