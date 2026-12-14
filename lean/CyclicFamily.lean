import CyclicUnion

/-! # The span of all responses in a family -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}


variable {r : Radial 40} {m : Model X y} {v : V}

namespace Rows
variable {ι : Type} (s : ι → Rows r m)

def total : Submodule ℂ (Target X) := ⨆ i, (s i).image

theorem member (i : ι) : (s i).image ≤ total s := le_iSup (fun j => (s j).image) i

theorem total_shift (D : End ℂ (Target X)) :
    (total s).map D = ⨆ i, (s i).image.map D := by
  apply le_antisymm
  · apply Submodule.map_le_iff_le_comap.mpr
    exact iSup_le fun i => Submodule.map_le_iff_le_comap.mp (le_iSup (fun j => (s j).image.map D) i)
  exact iSup_le fun i => Submodule.map_mono (member s i)

theorem stable : m.onRows.Invariant (total s) := by
  intro k
  have h : (total s).map (m.onRows.op k) ≤ total s := by
    rw [total_shift]
    apply iSup_le
    rintro i _ ⟨g,a,rfl⟩
    exact member s i ((s i).closed k _ a)
  exact fun g a => h ⟨g,a,rfl⟩

theorem together (p : ∀ i, (s i).image ≤ single (m := m) v) : finrank ℂ (total s) ≤ 1 := by
  by_cases l : ∀ i, (s i).image = ⊥
  · rw [show total s = ⊥ from bot_unique (iSup_le fun i => (l i).le),finrank_bot];decide
  push Not at l
  obtain ⟨i,a⟩ := l
  obtain ⟨x,h,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot a
  have u : total s ≤ (s i).image := by
    apply iSup_le
    intro j
    have t := (s i).pair_rank (s j) (p i) (p j)
    exact le_sup_right.trans (line_comparison t (Submodule.mem_sup_left h) n h)
  exact (Submodule.finrank_mono u).trans ((s i).single_rank v (p i))

end Rows

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Rows.stable
#print axioms Rank41.Cyclic.Rows.together
