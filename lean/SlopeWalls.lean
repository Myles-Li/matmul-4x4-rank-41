import SlopeAnchor

/-! # Only finitely many slopes lose an anchor -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


open CoefficientRankSum RectangularCompletion

theorem three_of_infinite {S : Set ℂ} (n : ¬ S.Finite) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  have get (q : Finset ℂ) : ∃ a ∈ S, a ∉ q := by
    by_contra! k
    exact n (q.finite_toSet.subset (fun _ h => k _ h))
  obtain ⟨a,u,_⟩ := get ∅
  obtain ⟨b,v,k⟩ := get {a}
  obtain ⟨c,w,l⟩ := get {a,b}
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at k l
  exact ⟨_,u,_,v,_,w,Ne.symm k,Ne.symm l.1,Ne.symm l.2⟩

namespace Chart
variable {d}

theorem Intact.plane (p : d.Intact) (a : ℂ) : Plane.Two (d.planeAt a) := by
  have h := (d.atSlope a).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (p (1,a) (by simp)),finrank_top,d.relations_dim,dimV,
    ← d.slope_kernel] at h
  unfold Plane.Two
  omega

theorem Intact.repetitions (p : d.Intact) (D : Submodule ℂ V) :
    {a | d.planeAt a = D}.Finite := by
  by_contra h
  obtain ⟨a,(ha : d.planeAt a = D),b,(hb : d.planeAt b = D),c,
    (hc : d.planeAt c = D),x,y,z⟩ := three_of_infinite h
  have j := p.spreading a b c x y z
  rw [hb,hc,← ha,sup_idem,sup_idem] at j
  have k : finrank ℂ (d.planeAt a) = 2 := p.plane a
  rw [j,finrank_top,dimV] at k
  contradiction

theorem Intact.walls (p : d.Intact) : {a | 6 < finrank ℂ (cuts r (d.planeAt a))}.Finite := by
  obtain ⟨A,N,h,q⟩ := nice_first d.eligible
  let I := {c : ℂ // (entries N - c • entries A).rank ≤ 2}
  let _ : Finite I := (finite_low h.high (entries N)).to_subtype
  let D (c : I) := ann (LinearMap.ker (entries N - c.val • entries A).mulVecLin)
  apply (Set.finite_iUnion (fun i : I => p.repetitions (D i))).subset
  intro a m
  obtain ⟨c,k,e⟩ := low_source h q (p.plane a) m
  exact Set.mem_iUnion.mpr ⟨⟨c,k⟩,e⟩

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Intact.walls
