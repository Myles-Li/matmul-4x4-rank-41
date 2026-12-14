import SlopeSpectrum

/-! # A pencil with no rank drop forces a complete vertical fiber -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


namespace Chart

def fiberAt (a : ℂ) (z : V) :=
  ∃ u ∈ t.sliceSpace, signal 40 d.f u = z ∧ signal 40 d.j u = a • z ∧ rowTerm z u ∈ t.pool

def Vertical :=
  ∃ z : V, r.y ⬝ᵥ z = 1 ∧ ∃ a b : ℂ, a ≠ b ∧ d.fiberAt a z ∧ d.fiberAt b z

variable {d}

theorem thin_fiber {a : ℂ} (p : (d.tilt a).Thin) :
    ∃ z ∈ purePoints t, d.fiberAt a z := by
  obtain ⟨z,e,u,k,h,m⟩ := p.pure
  change signal 40 d.f u = z at h
  have f := LinearMap.mem_ker.mp k.2
  rw [d.tilted,sub_eq_zero,h] at f
  have n : u ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    rw [← h,dotProduct_zero] at e
    exact zero_ne_one e
  exact ⟨z,⟨e,_,n,m⟩,u,k.1,h,f,m⟩

theorem Intact.vertical (p : d.Intact) : d.Vertical := by
  classical
  by_contra b
  let I := ↥(purePoints t)
  let _ : Finite I := d.finite_points
  have l (z : I) : {a | d.fiberAt a z.val}.Finite := by
    by_contra n
    obtain ⟨a,m,c,h,_,_,j,_⟩ := three_of_infinite n
    exact b ⟨z.val,z.property.1,a,c,j,m,h⟩
  obtain ⟨a,h⟩ := ((p.finite.union p.walls).union (Set.finite_iUnion l)).exists_notMem
  have n : ¬ (d.tilt a).Thin := by
    intro j
    obtain ⟨z,u,k⟩ := thin_fiber j
    exact h (Or.inr (Set.mem_iUnion.mpr ⟨⟨z,u⟩,k⟩))
  have w : finrank ℂ (cuts r (d.planeAt a)) ≤ 6 :=
    le_of_not_gt fun j => h (Or.inl (Or.inr j))
  exact h (Or.inl (Or.inl (regular_of (p.plane a) n w)))

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Intact.vertical
