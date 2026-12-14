import ThreeLanes

/-! # A large family supported on the image plane -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


private theorem kernel_estimate {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y] [FiniteDimensional ℂ Z]
    (S : Submodule ℂ X) (A : X →ₗ[ℂ] Y) (B : X →ₗ[ℂ] Z)
    (U : Submodule ℂ Z) (p : ∀ x ∈ S, A x = 0 → B x ∈ U)
    (q : ∀ x ∈ S, A x = 0 → B x = 0 → x = 0) :
    finrank ℂ S ≤ finrank ℂ Y + finrank ℂ U := by
  let L := A.domRestrict S
  let T := (B.domRestrict S).domRestrict (LinearMap.ker L)
  have sub : LinearMap.range T ≤ U := by
    rintro _ ⟨x,rfl⟩
    exact p _ x.val.property x.property
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    exact Subtype.ext (Subtype.ext (q _ x.val.property x.property h))
  have l := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj inj] at l
  exact L.finrank_range_add_finrank_ker.symm.le.trans
    (Nat.add_le_add (Submodule.finrank_le _) l)

variable {r s : Radial n}

theorem plane_rows (m : r.Mirror s) (a : ℂ) :
    finrank ℂ (s.onPlane r.p) ≤ finrank ℂ s.E + finrank ℂ (s.rowPairAt (r.axis a)) := by
  obtain ⟨u,v,g⟩ := m.front.row
  obtain ⟨w,q⟩ := g.onto (-a,1)
  have i : r.score w = -a := congrArg Prod.fst q
  have j : r.scoreN w = 1 := congrArg Prod.snd q
  have col (B : s.pairSpace) (b : B ∈ s.onPlane r.p) (h : s.slice (r.move w) B = 0) :
      B.val = vecMulVec (r.axis a) (vecMul r.d B.val) ∧
      s.mate B = vecMulVec (r.axis a) (vecMul r.d (s.mate B)) := by
    obtain ⟨x,y⟩ := s.pair_rows (s.mate_eq B)
    rw [m.sy] at x y
    obtain ⟨p,e⟩ := s.onPlane_iff.mp b
    obtain ⟨t,k⟩ := s.onPlane_iff (B := B) (b := r.move w) |>.mp h
    exact ⟨r.as_axis i j x p t,r.as_axis i j y e k⟩
  apply kernel_estimate _ (s.slice (r.move w)) (s.visit r.d)
  · intro B b h
    obtain ⟨x,y⟩ := col B b h
    apply s.rowPairAt_iff.mpr
    change send s.F s.X (vecMulVec (r.axis a) (vecMul r.d (s.mate B))) =
      send s.F s.P (vecMulVec (r.axis a) (vecMul r.d B.val))
    rw [← y,← x,s.mate_eq]
  · intro B b h e
    have k : vecMul r.d B.val = 0 := congrArg Prod.fst e
    apply Subtype.ext
    exact (col B b h).1.trans (by rw [k,vecMulVec_zero]; rfl)

theorem Mirror.plane_le {r s : Radial 40} (m : r.Mirror s) (o : r.Selected)
    (g : Screened r.F r.y) (f : finrank ℂ s.pairSpace ≤ 6) :
    finrank ℂ (s.onPlane r.p) ≤ finrank ℂ s.E + 2 := by
  by_contra! high
  apply m.no_three_axes o g f
  intro a
  have k := plane_rows m a
  omega

end Rank41.Radial

#print axioms Rank41.Radial.plane_rows
#print axioms Rank41.Radial.Mirror.plane_le
