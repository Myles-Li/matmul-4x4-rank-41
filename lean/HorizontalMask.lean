import HorizontalDiagonal

/-! # Disjoint supports for first and second inputs -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


open Rank41.Cub
variable {v : V} {x y : Words 40}

def mask (r : Radial 40) (x : Words 40) := Finset.univ.filter fun i => x i = 0 ∧ i ∉ r.I

theorem mask_iff {i : Fin 40} : i ∈ mask r x ↔ x i = 0 ∧ i ∉ r.I := by simp [mask]

theorem Tests.count (c : r.Covered) (h : Tests r v x) (n : v ≠ 0) (D : Submodule ℂ V) :
    finrank ℂ (cuts r D ⊓ LinearMap.ker (weight r x) : Submodule ℂ Mat4) ≤
      finrank ℂ (directions r.F (mask r x) v) := by
  obtain ⟨a,o⟩ := normalized_dot n
  have l : cuts r D ⊓ LinearMap.ker (weight r x) ≤
      (directions r.F (mask r x) v).map (colOuter v) := by
    intro M p
    have k := h M p.1.2 p.2
    have z := recover_outer o (M := M) (LinearMap.ext fun u => vanishOn_iff.mp k _ u.property)
    refine ⟨M *ᵥ a,fun i f => ?_,z.symm⟩
    rw [← z]
    by_cases j : i ∈ r.I
    · have b := first_iff.mp p.1.2
      exact c _ b.1 b.2 _ (r.silent _ j)
    exact (mul_eq_zero.mp (show x i * r.F.left i M = 0 from congrFun
      (LinearMap.mem_ker.mp p.2) i)).resolve_left fun e => f (mask_iff.mpr ⟨e,j⟩)
  exact (Submodule.finrank_mono l).trans (Submodule.finrank_map_le _ _)

theorem Row.control (h : Row r v b W y) (l : W ≤ columnsIn (perp v))
    {s : Finset (Fin 40)} (a : s ⊆ mask r x) (z : ∀ i, x i = 0 → y i = 0) :
    (cuts r (Section (perp v) b)).map (weight r y) ≤
      (sectionAt (isolated r.F (perp v) s) (perp b)).map (Slc.record r.F r.i r.j) := by
  rintro _ ⟨M,m,rfl⟩
  obtain ⟨B,q,e⟩ := h M m
  refine ⟨B,⟨(isolated_iff _ _ _ _).mpr ⟨l q.1,?_⟩,q.2⟩,e.symm⟩
  intro i f
  obtain ⟨u,k⟩ := mask_iff.mp (a f)
  have y' := congrFun e.symm i
  change ev r.F r.i r.j B i = y i * r.F.left i M at y'
  rwa [ev,if_neg (fun p => k (r.ij_subset (by simpa using p))),z _ u,zero_mul] at y'

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.Tests.count
#print axioms Rank41.Ten.Horizontal.Row.control
