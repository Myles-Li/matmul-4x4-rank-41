import SevenWeights

/-! # At most one independent eigenmap at each weight -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y} {v : V}

namespace Rows
variable (w : Rows r m)

theorem pure_of_unique (w : Rows r m) (q : ∀ u ∈ w.weights, u = v) :
    w.image ≤ single (m := m) v := by
  by_cases a : w.image = ⊥
  · rw [a];exact bot_le
  obtain ⟨u,p⟩ := w.some_weight a
  have k : v ∈ w.weights := (q u p) ▸ p
  apply First.pure
  intro i
  rw [← w.diff_image]
  apply pure_of_unique (w.diff v i)
  intro t b
  apply q
  intro e
  apply b
  apply bot_unique
  exact (inf_le_inf_right _ (w.diff_le v i)).trans (show w.fiber t ≤ ⊥ from e.le)
termination_by finrank ℂ w.image
decreasing_by exact w.diff_lt k _

theorem keep_fiber {u : V} {i : Fin 4} (d : v i ≠ u i) :
    w.fiber v ≤ (w.diff u i).fiber v := by
  intro g h
  refine ⟨?_,h.2⟩
  rw [w.diff_image]
  apply ((w.image.map (m.delta u i)).smul_mem_iff (sub_ne_zero.mpr d)).mp
  refine ⟨g,h.1,?_⟩
  rw [m.delta_eq,sub_smul]
  exact congrArg (· - u i • g) (LinearMap.ext (h.2 i))

theorem fiber_rank (w : Rows r m) (v : V) : finrank ℂ (w.fiber v) ≤ 1 := by
  by_cases p : ∀ u ∈ w.weights, u = v
  · exact (Submodule.finrank_mono (show w.fiber v ≤ w.image from inf_le_left)).trans
      (w.single_rank v (w.pure_of_unique p))
  push Not at p
  obtain ⟨u,a,b⟩ := p
  obtain ⟨i,d⟩ := Function.ne_iff.mp (Ne.symm b)
  exact (Submodule.finrank_mono (w.keep_fiber d)).trans (fiber_rank (w.diff u i) v)
termination_by finrank ℂ w.image
decreasing_by exact w.diff_lt a _

end Rows

end Rank41.Seven

#print axioms Rank41.Seven.Rows.fiber_rank
