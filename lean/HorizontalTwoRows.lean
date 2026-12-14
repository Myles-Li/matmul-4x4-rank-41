import HorizontalPeak

/-! # A missing fiber forces a common plane of rows -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


theorem two_rows (p : Peak W b) (m : finrank ℂ D = 3) (l : W ≤ columnsIn D)
    (u : finrank ℂ W ≤ 4) (a : 2 ≤ finrank ℂ (sectionAt W (perp b)))
    (f : ¬ AllColumns W D) :
    finrank ℂ W = 4 ∧ ∃ J, W ≤ rowsIn J ∧ finrank ℂ J = 2 := by
  unfold AllColumns at f
  push Not at f
  obtain ⟨x,e,h⟩ := f
  have n : x ≠ 0 := by
    intro z
    have g : fiber W x = ⊤ := top_unique fun _ _ => (mem_fiber _).mpr
      (by rw [z,zero_vecMulVec];exact W.zero_mem)
    rw [g,finrank_top,dimV] at h
    contradiction
  have j := p.each m l e n
  have r : price W b + finrank ℂ (sectionAt W (perp b)) = finrank ℂ W := by
    have k := Twv.balance W (atRow b)
    rw [cut_step] at k
    exact k
  have t : finrank ℂ W = 4 := by omega
  have z : price W b = 2 := by omega
  obtain ⟨c,d,k⟩ := joint m l e n (by omega)
  let A := W ⊓ LinearMap.ker (atRow c)
  have g := Twv.balance A (atRow d)
  rw [show A ⊓ LinearMap.ker (atRow d) = ⊥ from k,finrank_bot,add_zero] at g
  have i := Twv.balance W (atRow c)
  change finrank ℂ (W.map (atRow c)) + finrank ℂ A = finrank ℂ W at i
  have v := Submodule.map_mono (f := atRow d) (show A ≤ W from inf_le_left)
  have y := Submodule.finrank_mono v
  have pc := p c
  have pd := p d
  unfold price at z
  have ec : finrank ℂ (W.map (atRow c)) = 2 := by omega
  have ed : finrank ℂ (W.map (atRow d)) = 2 := by omega
  have ac := Submodule.eq_of_le_of_finrank_le v (by omega)
  have lc := Peak.kernel (show Peak W c from fun a => (p a).trans (z.trans ec.symm).le)
  have ld := Peak.kernel (show Peak W d from fun a => (p a).trans (z.trans ed.symm).le)
  have s : W.map (atRow d) ≤ W.map (atRow c) := by
    rw [← ac]
    rintro _ ⟨N,q,rfl⟩
    exact lc q d
  refine ⟨t,_,?_,ec⟩
  intro M w b'
  have o : atRow d M ∈ A.map (atRow d) := ac.ge ⟨M,w,rfl⟩
  obtain ⟨N,q,e⟩ := o
  have j : M-N ∈ W ⊓ LinearMap.ker (atRow d) :=
    ⟨W.sub_mem w q.1,LinearMap.mem_ker.mpr (by rw [map_sub,e,sub_self])⟩
  have i := s (ld j b')
  rw [vecMul_sub] at i
  exact ((W.map (atRow c)).sub_mem_iff_left (lc q b')).mp i

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.two_rows
