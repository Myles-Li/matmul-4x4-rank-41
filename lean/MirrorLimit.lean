import LastAxis
import WatchPencil
import AlignedBarrier

/-! # The small-codimension reverse test in either direction -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


theorem mirror_pair {s : Radial n} (m : r.Mirror s)
    (size : finrank ℂ r.Q < finrank ℂ r.G) (small : finrank ℂ r.Q ≤ 4) : s.HasPair := by
  obtain ⟨u,v,d⟩ := m.front.row
  rcases r.small_missing m.front m.scores u v size small with ⟨f,l⟩ | ⟨t,f,l⟩
  · exact r.last_row m d.ad d.nd l
  have a : r.score (v - t • u) = -t := by
    rw [map_sub,map_smul,d.ad,d.ae,smul_eq_mul,mul_one,zero_sub]
  have b : r.scoreN (v - t • u) = 1 := by
    rw [map_sub,map_smul,d.ne,d.nd,smul_zero,sub_zero]
  obtain ⟨w,⟨z,al⟩,nw,_⟩ := r.lost_row m a b l
  exact ⟨r.across m t,w,z,fun e => r.axis_ne t (congrArg Subtype.val e),nw,al⟩

theorem regular_pair (o : r.Regular) (c : r.Covered) (h : n ≤ 40) (p : r.HasPair) :
    16 ≤ finrank ℂ r.simult ∨ (n = 40 ∧ finrank ℂ r.simult = 15 ∧ Thirty) := by
  obtain ⟨z,u,v,nz,nu,al⟩ := p
  by_cases t : 16 ≤ finrank ℂ r.simult
  · exact Or.inl t
  exact Or.inr (r.aligned_limit o h c nz nu al (by omega))

theorem plane_pair (p : 0 < finrank ℂ r.E)
    (big : 2 * finrank ℂ r.E ≤ finrank ℂ r.pairSpace) : r.HasPair := by
  obtain ⟨z,u,v,nz,nu,al,_⟩ := r.column_plane p big
  exact ⟨z,u,v,nz,nu,al⟩

end Rank41.Radial

#print axioms Rank41.Radial.mirror_pair
#print axioms Rank41.Radial.regular_pair
