import SevenMoving

/-! # Simultaneous avoidance near the original hyperplane -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv


open Filter Topology

theorem wall {D : Submodule ℂ V} (d : D ≠ ⊤) :
    ∃ K : Submodule ℂ V, K ≠ ⊤ ∧ ∀ b : V, b ≠ 0 → perp b ≤ D → b ∈ K := by
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr d)
  rw [finrank_top,dimV] at lt
  by_cases h : finrank ℂ D = 3
  · refine ⟨ann D,?_,?_⟩
    · intro e
      have k := ann_dim D
      rw [e,h,finrank_top,dimV] at k
      contradiction
    intro b n l
    have eq := Submodule.eq_of_le_of_finrank_le l (h.trans (perp_dim n).symm).le
    exact ann_iff.mpr fun _ a => eq.ge a
  refine ⟨⊥,bot_ne_top,?_⟩
  intro b n l
  have t := Submodule.finrank_mono l
  rw [perp_dim n] at t
  exact (h (le_antisymm (Nat.le_of_lt_succ lt) t)).elim

theorem off_walls {ι : Type} [Finite ι] {y a : V} (n : a ≠ 0)
    (D : ι → Submodule ℂ V) (h : ∀ i, D i ≠ ⊤)
    (P : V → Prop) (p : ∀ v, ∀ᶠ t in 𝓝 (0 : ℂ), P (step y v t))
    (u : ∀ b, P b → b ≠ 0) :
    ∃ b, P b ∧ a ∉ perp b ∧ ∀ i, ¬ perp b ≤ D i := by
  choose K k l using fun i => wall (h i)
  have j : perp a ≠ ⊤ := by
    intro e
    have f := perp_dim n
    rw [e,finrank_top,dimV] at f
    contradiction
  have z := (Motion.proper _ j).avoid K k
  obtain ⟨v,m⟩ := z.1
  have c : ∀ᶠ t in 𝓝[≠] (0 : ℂ), P (y - t • v) := by
    simpa only [step,smul_neg,sub_eq_add_neg] using
      (eventually_nhdsWithin_of_eventually_nhds (s := ({0} : Set ℂ)ᶜ) (p (-v)))
  obtain ⟨t,q,w,b⟩ := (c.and ((z.2 _ m y).filter_mono (nhdsNE_le_cofinite 0))).exists
  refine ⟨_,q,?_,fun i x => b i (l i _ (u _ q) x)⟩
  intro e
  exact w ((dotProduct_comm _ _).trans (show (y - t • v) ⬝ᵥ a = 0 from e))

end Rank41.Seven

#print axioms Rank41.Seven.off_walls
