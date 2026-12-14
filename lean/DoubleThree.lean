import DoubleLocal

/-! # At most three matching pairs at the second step -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


theorem System.orbit (g : System t) {x : r.pairSpace} (n : x ≠ 0) : 2 ≤ rk (t.A.flip x) := by
  apply (grid_rank g.no n).trans
  apply rk_mono
  intro c h
  change t.A c x = 0 at h
  change r.slice c x = 0
  rw [← t.read,h,map_zero]

namespace Chart
variable (d : Chart t)

theorem first_kernel {s : Two} (n : s ≠ 0) {x : r.pairSpace}
    (u : x ≠ 0) (p : along r.pairSpace s x ∈ d.stepSpace) :
    2 ≤ finrank ℂ (d.one ⊓ LinearMap.ker (away r.pairSpace s) :
      Submodule ℂ (r.pairSpace × r.pairSpace)) := by
  rw [away_ker n]
  have m : (LinearMap.range (t.A.flip x)).map (along r.pairSpace s) ≤
      d.one ⊓ LinearMap.range (along r.pairSpace s) := by
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨d.step_input p a,_,rfl⟩
  apply le_trans _ (Submodule.finrank_mono m)
  rw [mono_dim _ (along_inj n)]
  exact d.orbit u

theorem three : finrank ℂ d.stepSpace ≤ 3 := by
  by_contra! bad
  have h : d.stepSpace ≤ (⊤ : Submodule ℂ r.pairSpace).prod ⊤ :=
    fun _ _ => ⟨Submodule.mem_top,Submodule.mem_top⟩
  obtain ⟨s,n,x,u,p⟩ := proportional h (by omega) (by rw [finrank_top,d.dim]; omega)
  let L := away r.pairSpace s
  let A := d.stepSpace.map L
  let B := d.one.map L
  have a : 3 ≤ finrank ℂ A := by
    have j := d.step_kernel n
    have k := balance d.stepSpace (away r.pairSpace s)
    unfold A L
    omega
  have b : finrank ℂ B ≤ 3 := by
    have j := d.first_kernel n u p
    have k := balance d.one (away r.pairSpace s)
    have l := d.one_le
    unfold B L
    omega
  have eq : A = B := Submodule.eq_of_le_of_finrank_le
    (Submodule.map_mono d.step_le) (b.trans a)
  have stable : Preserved t A := by
    rintro c _ ⟨⟨v,w⟩,m,rfl⟩
    rw [eq]
    refine ⟨_,d.step_iff.mp m c,?_⟩
    change s.2 • t.A c v - s.1 • t.A c w = t.A c (s.2 • v - s.1 • w)
    rw [map_sub,map_smul,map_smul]
  have top := d.irreducible stable (by intro z;rw [z,finrank_bot] at a;contradiction)
  rw [← eq,top,finrank_top,d.dim] at b
  contradiction

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.three
