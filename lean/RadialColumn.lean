import SharedPencil

/-! # Radial transfers on a common plane of columns -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


theorem axes_orthogonal : r.axisPlane ≤ perp r.p := by
  apply r.axes_generated one_ne_zero
  all_goals
    change r.p ⬝ᵥ r.axis _ = 0
    rw [axis_dot,obs_p,obsN_p,mul_zero,add_zero]

theorem from_axes {D : Mat4} {p : V} (a : vecMul r.x D = 0) (b : vecMul r.p D = 0)
    (h : r.axisPlane ≤ perp p) : vecMul p D = 0 := by
  obtain ⟨x,y,c,d,e⟩ := r.span4 p
  have k (t : ℂ) : p ⬝ᵥ r.axis t = 0 := h (r.in_axes t)
  have i := k 0
  have j := k 1
  rw [← e] at i j ⊢
  simp only [add_dotProduct,smul_dotProduct,axis_d,axis_e,
    show r.x ⬝ᵥ r.axis 0 = 0 from r.axes_off (r.in_axes _),
    show r.x ⬝ᵥ r.axis 1 = 0 from r.axes_off (r.in_axes _),
    show r.p ⬝ᵥ r.axis 0 = 0 from r.axes_orthogonal (r.in_axes _),
    show r.p ⬝ᵥ r.axis 1 = 0 from r.axes_orthogonal (r.in_axes _),
    smul_eq_mul,mul_zero,mul_one,zero_add,add_zero] at i j
  rw [i,zero_add] at j
  simp only [add_vecMul,smul_vecMul,a,b,smul_zero,i,j,zero_smul,add_zero]

variable {r s u v : Radial n} {p : V × V} {z w : V} {a t : ℂ}

theorem Concentrated.side (h : r.Concentrated s) (m : r.Mirror s)
    (e : p ∈ s.rowPairAt z) (l : z ∈ r.axisPlane) :
    r.Side s (vecMulVec z p.1) 0 := by
  have pz : r.p ⬝ᵥ z = 0 := r.axes_orthogonal l
  have k : s.lanes z ⟨p,e⟩ ∈ s.onPlane r.p := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    exact (s.visit_lane r.p z ⟨p,e⟩).trans (by rw [pz,zero_smul];rfl)
  obtain ⟨D,d⟩ := h.2 _ k
  have zero : r.onTangent (r.move 0) 0 = 0 := by simp [onTangent,move,lift]
  refine ⟨m.sy,?_,?_,⟨D,?_⟩,⟨0,?_⟩,?_,?_⟩
  · rw [← onTangent_P]
    exact m.keep (r.g.pure_respects r.pure)
  · rw [zero]
    exact fun i _ => map_zero _
  · rw [← onTangent_P]
    exact d
  · rw [zero]
    change send s.F s.X 0 = pack s.F (vecMulVec z p.1) 0
    rw [map_zero,map_zero]
  · simp [onTangent,vecMulVec_mul,vecMul_vecMulVec,pz]
  · rw [zero,Matrix.zero_mul]

theorem Concentrated.carried (h : u.Concentrated v) (j : u.Mirror v)
    (k : s.Turn v t) (e : p ∈ s.rowPairAt z) (l : z ∈ u.axisPlane) :
    u.Side s (vecMulVec z p.1) 0 := by
  have a := h.side j (k.row_map z ⟨p,e,rfl⟩) l
  obtain ⟨D,d⟩ := a.left
  obtain ⟨B,b⟩ := a.right
  refine ⟨k.y.symm.trans j.sy,k.kept a.radial,k.kept a.mixed,
    ⟨D,k.carry e d a.radial⟩,⟨B,k.carry e b a.mixed⟩,?_,?_⟩
  · have f : u.p ⬝ᵥ z = 0 := u.axes_orthogonal l
    simp [onTangent,vecMulVec_mul,vecMul_vecMulVec,f]
  · simp [onTangent,move,lift]

theorem Side.radial_column {x : V} (l : r.Side s (vecMulVec z x) w)
    (k : u.Side s (vecMulVec z x) 0) (ind : u.y ∉ ray r.y)
    (same : r.axisPlane = u.axisPlane) (i : r.score w = -a) (j : r.scoreN w = 1)
    (h : r.axis a ∈ ray z) : r.onTangent r.p 0 ∈ s.carriedTo z x := by
  obtain ⟨D,d⟩ := l.left
  obtain ⟨E,e⟩ := l.right
  obtain ⟨B,b⟩ := k.left
  have kill {F : Mat4} {v g : V} (q : s.LiftsTo (vecMulVec z x) (r.onTangent v g) F)
      (t : Respects s.F s.X (r.onTangent v g))
      (o : r.onTangent v g * vecMulVec z x = 0) : vecMul r.p F = 0 := by
    have c := s.silent_lift q o
    rw [k.same] at c
    exact u.from_axes c (commute_on l k ind q b t k.radial o k.killP) (same.ge.trans r.axes_orthogonal)
  have v := s.silent_lift d l.killP
  rw [l.same] at v
  have g := s.commute_lifts d e l.radial l.mixed
  rw [onTangent,onTangent,Matrix.add_mul,Matrix.add_mul,vecMulVec_mul,vecMulVec_mul,
    vecMulVec_mul,vecMulVec_mul,v,kill e l.mixed l.killW,zero_vecMulVec,
    vecMulVec_zero,vecMulVec_zero,add_zero,add_zero] at g
  have c := r.as_axis i j v (kill d l.radial l.killP)
    ((vecMulVec_eq_zero.mp g).resolve_left r.g.toFrame.right_ne)
  obtain ⟨q,zq⟩ := Submodule.mem_span_singleton.mp h
  rw [← zq,smul_vecMulVec,← vecMulVec_smul] at c
  rw [c] at d
  exact s.carried_mem d

end Rank41.Radial

#print axioms Rank41.Radial.Concentrated.carried
#print axioms Rank41.Radial.from_axes
