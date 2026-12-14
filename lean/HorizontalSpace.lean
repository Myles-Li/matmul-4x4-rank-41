import HorizontalChoice

/-! # Section inputs and the words of a local contraction -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


variable {v : V}

theorem cuts_lower (h : finrank ℂ D = 2) (r : Radial 40) : 6 ≤ finrank ℂ (cuts r D) := by
  have a : (LinearMap.ker (onPlane r D)).map (firstSlot r).subtype ≤ cuts r D := by
    rintro _ ⟨M,m,rfl⟩
    exact ⟨vanishOn_iff.mpr fun x e => LinearMap.congr_fun
      (LinearMap.mem_ker.mp m) ⟨x,e⟩,M.property⟩
  have k := Submodule.finrank_mono a
  rw [Submodule.finrank_map_subtype_eq] at k
  exact (plane_bound h r).trans k

theorem cuts_upper (n : v ≠ 0) (r : Radial 40) : finrank ℂ (cuts r (perp v)) ≤ 4 := by
  obtain ⟨x,w⟩ := normalized_dot n
  have k : cuts r (perp v) ≤ LinearMap.range (colOuter v) := by
    intro M h
    exact ⟨_,(recover_outer w (M := M) (LinearMap.ext fun a =>
      vanishOn_iff.mp h.1 _ a.property)).symm⟩
  exact (Submodule.finrank_mono k).trans ((colOuter v).finrank_range_le.trans dimV.le)

def weight (r : Radial 40) (w : Words 40) : Mat4 →ₗ[ℂ] Words 40 :=
  LinearMap.pi (fun i => w i • r.F.left i)

theorem weight_apply (w : Words 40) (M : Mat4) :
    weight r w M = Twv.diag r.F M w := funext fun i => mul_comm (w i) (r.F.left i M)

def Row (r : Radial 40) (v b : V) (W : Submodule ℂ Mat4) (w : Words 40) :=
  ∀ M ∈ cuts r (Section (perp v) b), ∃ B ∈ sectionAt W (perp b),
    weight r w M = Slc.record r.F r.i r.j B

def Tests (r : Radial 40) (v : V) (w : Words 40) :=
  ∀ M ∈ firstSlot r, weight r w M = 0 → M ∈ vanishOn (perp v)

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.cuts_lower
#print axioms Rank41.Ten.Horizontal.cuts_upper
