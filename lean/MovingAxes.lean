import AxisLanes

/-! # Comparing simultaneous transfers at two parameters -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


def VisibleAxes (s : Radial n) := ∀ᶠ t in 𝓝[≠] (0 : ℂ), Sees s.F (r.axis t)

theorem transmitting_multiple (s : Radial n) {z y w : V} (l : y ∈ ray z) :
    r.transmitting s z w ≤ r.transmitting s y w := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp l
  rintro ⟨u,v⟩ ⟨a,⟨D,d⟩,⟨E,e⟩⟩
  have A := s.rowPairAt_iff.mp a
  change send s.F s.X D = send s.F (trMat r.P) (vecMulVec z u) at d
  change send s.F s.X E = send s.F (trMat (r.dir w)) (vecMulVec z u) at e
  refine ⟨s.rowPairAt_iff.mpr ?_,⟨c • D,?_⟩,⟨c • E,?_⟩⟩
  · rw [smul_vecMulVec,smul_vecMulVec,map_smul,map_smul,A]
  · change send s.F s.X (c • D) = send s.F (trMat r.P) (vecMulVec (c • z) u)
    rw [smul_vecMulVec,map_smul,map_smul,d]
  · change send s.F s.X (c • E) = send s.F (trMat (r.dir w)) (vecMulVec (c • z) u)
    rw [smul_vecMulVec,map_smul,map_smul,e]

theorem anti_large {r s u v : Radial 40} (m : r.Mirror s) (j : u.Mirror v)
    {t : ℂ} (k : s.Turn v t) (nt : t ≠ 0) (vis : r.VisibleAxes s) (o : s.Selected)
    (small : finrank ℂ s.pairSpace ≤ 6) (h : r.ManyRows) (e : u.ManyRows) : False := by
  have q := h.two_at m
  have q' : u.TwoAt s := fun b => (e.two_at j b).trans (k.reverse.enough _)
  have z := r.axes_match o.read m.sy.symm (j.sy.symm.trans k.y) q q' small
  have g : ¬ r.axisPlane ≤ perp u.d := by
    rw [z]
    intro l
    exact one_ne_zero ((u.axis_d 0).symm.trans (l (u.in_axes 0)))
  obtain ⟨a,see,n⟩ := (vis.and ((r.escape_axis g).filter_mono (nhdsNE_le_cofinite 0))).exists
  obtain ⟨b,lb⟩ := u.axes_open (z.le (r.in_axes a)) n
  obtain ⟨c,lc⟩ := Submodule.mem_span_singleton.mp lb
  have nc : c ≠ 0 := by intro p; rw [p,zero_smul] at lc; exact u.axis_ne b lc.symm
  have back : r.axis a ∈ ray (u.axis b) := Submodule.mem_span_singleton.mpr
    ⟨c⁻¹,by rw [← lc,inv_smul_smul₀ nc]⟩
  obtain ⟨_,_,A⟩ := m.front.row
  obtain ⟨_,_,B⟩ := j.front.row
  obtain ⟨w,p⟩ := A.onto (-a,1)
  obtain ⟨w',p'⟩ := B.onto (-b,1)
  have i : r.score w = -a := congrArg Prod.fst p
  have d : r.scoreN w = 1 := congrArg Prod.snd p
  have i' : u.score w' = -b := congrArg Prod.fst p'
  have d' : u.scoreN w' = 1 := congrArg Prod.snd p'
  exact no_joint m j k nt i d i' d' lb see (r.transmit_two m i d h)
    ((u.transmit_two j i' d' e).trans (Submodule.finrank_mono (u.transmitting_multiple v back)))

end Rank41.Radial

#print axioms Rank41.Radial.anti_large
