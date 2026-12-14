import TwvLift
import TwvPair
import TwvCommutator
import NormalSpace

/-! # Two independent dimensions with no residual correction -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


open Pencil

theorem extend_ray (S : Submodule ℂ V) (d : ℕ) (low : d ≤ finrank ℂ S) (high : d < 4) :
    ∃ c, d + 1 ≤ finrank ℂ (S ⊔ ray c : Submodule ℂ V) := by
  by_cases big : S = ⊤
  · exact ⟨0,by rw [big,top_sup_eq,finrank_top,dimV]; omega⟩
  obtain ⟨c,hc⟩ := (Motion.proper S big).1
  have h : S < S ⊔ ray c := lt_of_le_of_ne le_sup_left
    (fun e => hc ((sup_eq_left.mp e.symm) (in_ray c)))
  exact ⟨c,lt_of_le_of_lt low (Submodule.finrank_lt_finrank_of_lt h)⟩

namespace Frame
variable (t : Frame r)

theorem base_free (pos : 0 < finrank ℂ r.pairSpace) : FreeRow r.y t.b := by
  apply free_row_iff.mpr
  intro h
  obtain ⟨a,h⟩ := Submodule.mem_span_singleton.mp h
  have : Nontrivial r.pairSpace := finrank_pos_iff.mp pos
  obtain ⟨u,nu⟩ := exists_ne (0 : r.pairSpace)
  exact nu (by rw [← t.normalized u,← h,map_smul,LinearMap.smul_apply,t.read_y,smul_zero])

theorem two_tests (s : ¬ r.HasPair) (pos : 0 < finrank ℂ r.pairSpace) :
    ∃ c d, ¬ Eigenline (t.A c) (t.A d) := by
  have dy := dim_normalSpace r.g.toFrame.right_ne (t.base_free pos)
  obtain ⟨c,hc⟩ := extend_ray _ 2 dy.ge (by decide)
  obtain ⟨d,hd⟩ := extend_ray _ 3 hc (by decide)
  refine ⟨c,d,?_⟩
  rintro ⟨u,nu,a,b,hau,hbu⟩
  let R := Submodule.span ℂ {u}
  let S := R.comap (t.A.flip u)
  have incl (z : V) (e : t.A z u ∈ R) : ray z ≤ S :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr e
  have hy : ray r.y ≤ S := incl _ (by rw [t.read_y]; exact R.zero_mem)
  have hb : ray t.b ≤ S := incl _ (by rw [t.normalized]; exact Submodule.subset_span rfl)
  have h₁ : ray c ≤ S := incl _ (Submodule.mem_span_singleton.mpr ⟨a,hau.symm⟩)
  have h₂ : ray d ≤ S := incl _ (Submodule.mem_span_singleton.mpr ⟨b,hbu.symm⟩)
  have top : S = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
    (by
      rw [finrank_top,dimV]
      exact hd.trans (Submodule.finrank_mono (sup_le (sup_le (sup_le hy hb) h₁) h₂)))
  have sub : LinearMap.range (r.pairedGrid u) ≤ Submodule.span ℂ {r.slice t.b u} := by
    rintro _ ⟨v,rfl⟩
    have hv : t.A v u ∈ R := show v ∈ S by rw [top]; trivial
    obtain ⟨w,hw⟩ := Submodule.mem_span_singleton.mp hv
    exact Submodule.mem_span_singleton.mpr ⟨w,by rw [← map_smul,hw,t.read]; rfl⟩
  have nz : r.slice t.b u ≠ 0 := fun h => nu (t.ok.1 (h.trans (map_zero _).symm))
  have h := (grid_rank s nu).trans (Submodule.finrank_mono sub)
  rw [finrank_span_singleton nz] at h
  contradiction

theorem comm_two (s : ¬ r.HasPair) (pos : 0 < finrank ℂ r.pairSpace) :
    ∃ c d, 2 ≤ rk (t.comm c d) := by
  have : Nontrivial r.pairSpace := finrank_pos_iff.mp pos
  obtain ⟨c,d,ne⟩ := t.two_tests s pos
  exact ⟨c,d,comm_rank ne⟩

def flat : Submodule ℂ r.pairSpace :=
  ⨅ x, ⨅ a, LinearMap.ker (t.residual x a)

theorem flat_iff {u : r.pairSpace} : u ∈ t.flat ↔ ∀ x a, t.residual x a u = 0 := by
  simp only [flat,Submodule.mem_iInf,LinearMap.mem_ker]

theorem flat_two (s : ¬ r.HasPair) (pos : 0 < finrank ℂ r.pairSpace) :
    2 ≤ finrank ℂ t.flat := by
  obtain ⟨c,d,lo⟩ := t.comm_two s pos
  exact lo.trans (Submodule.finrank_mono (show LinearMap.range (t.comm c d) ≤ t.flat by
    rintro _ ⟨u,rfl⟩
    exact t.flat_iff.mpr fun x a => t.residual_comm x a c d u))

theorem all_flat (s : ¬ r.HasPair) (f : finrank ℂ r.pairSpace = 2)
    (x a : V) (u : r.pairSpace) : t.residual x a u = 0 := by
  have e : t.flat = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
    (by rw [finrank_top,f]; exact t.flat_two s (by omega))
  exact t.flat_iff.mp (show u ∈ t.flat by rw [e]; trivial) x a

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.flat_two
#print axioms Rank41.Twv.Frame.all_flat
