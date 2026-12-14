import CyclicFamily

/-! # Simultaneous descent for a family of systems -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}


variable {r : Radial 40} {m : Model X y} {v : V}

namespace Rows
variable {ι : Type} (s : ι → Rows r m)

def eigenspace (v : V) := total s ⊓ single (m := m) v

def translate (v : V) (k : Fin 4) (i : ι) := (s i).diff v k

theorem translate_total (v : V) (k : Fin 4) :
    total (translate s v k) = (total s).map (m.delta v k) := by
  rw [total_shift]
  exact iSup_congr fun i => (s i).diff_image _ _

theorem descend (a : eigenspace s v ≠ ⊥) (k : Fin 4) :
    finrank ℂ (total (translate s v k)) < finrank ℂ (total s) := by
  have j : eigenspace s v ≤ total s ⊓ LinearMap.ker (m.delta v k) :=
    fun _ h => ⟨h.1,single_iff.mp h.2 k⟩
  have t := (positive_sub a).trans_le (Submodule.finrank_mono j)
  rw [translate_total]
  exact (Nat.lt_add_of_pos_right t).trans_eq (balance _ _)

theorem retain {u : V} {k : Fin 4} (d : v k ≠ u k) :
    eigenspace s v ≤ eigenspace (translate s u k) v := by
  intro g h
  refine ⟨?_,h.2⟩
  rw [translate_total]
  apply ((Submodule.map _ (total s)).smul_mem_iff (sub_ne_zero.mpr d)).mp
  refine ⟨g,h.1,?_⟩
  rw [m.delta_eq,sub_smul]
  exact congrArg (· - u k • g) (LinearMap.ext (h.2 k))

theorem unique_line (s : ι → Rows r m) (v : V) : finrank ℂ (eigenspace s v) ≤ 1 := by
  by_cases p : ∀ u, eigenspace s u ≠ ⊥ → u = v
  · refine (Submodule.finrank_mono (show eigenspace s v ≤ total s from inf_le_left)).trans ?_
    apply together (v := v)
    intro i
    apply (s i).pure_of_unique
    intro u a
    apply p
    intro e
    exact a (bot_unique ((inf_le_inf_right _ (member s i)).trans e.le))
  push Not at p
  obtain ⟨u,a,b⟩ := p
  obtain ⟨k,d⟩ := Function.ne_iff.mp (Ne.symm b)
  exact (Submodule.finrank_mono (retain s d)).trans (unique_line (translate s u k) v)
termination_by finrank ℂ (total s)
decreasing_by exact descend s a _

end Rows

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Rows.unique_line
