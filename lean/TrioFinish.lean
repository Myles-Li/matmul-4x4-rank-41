import TrioExclusion

/-! # Exclusion of five paired dimensions -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}


theorem Case.impossible (a : Case r s) (p : Maximal r.F r.y) (q : Augmented r.F r.y)
    (o : Outside (outputWalls r.F) r.y) (b : Outside (tripleWalls r.F) r.y) : False := by
  obtain ⟨h,k,m,n⟩ := a.extra
  by_cases t : ∃ c : ℂ, k - c • h ∈ r.W
  · obtain ⟨c,l⟩ := t
    obtain ⟨v,j⟩ := a.parallel m n l
    exact j.impossible o b
  have g : Independent r s h k := ⟨a,m,n,not_exists.mp t,o⟩
  obtain ⟨f⟩ := g.five_groups p
  obtain ⟨u⟩ := f.trio
  exact u.impossible q b

theorem reduction {κ : Type} [Finite κ]
    (P : Square ℂ (Fin 40) → V → Prop) (pP : ∀ F, Selectable (P F))
    (L : Square ℂ (Fin 40) → κ → Submodule ℂ V)
    (F : Square ℂ (Fin 40)) (h : Correct F) :
    ∃ r s : Radial 40, r.FinalChart s ∧ finrank ℂ r.simult = 12 ∧
      finrank ℂ r.E = 4 ∧ finrank ℂ r.pairSpace = 4 ∧ finrank ℂ r.G = finrank ℂ r.Q ∧
      2 ≤ finrank ℂ r.H ∧ (∃ t : Twv.Frame r, t.Closed ∧ t.Unstable) ∧
      P r.F r.y ∧ Outside (L r.F) r.y := by
  obtain ⟨r,s,a,d,⟨b,c,p⟩,q⟩ := last_chart
    (fun G y => Maximal G y ∧ Augmented G y ∧ P G y)
    (fun G => (selectable G).and ((augmented_selectable G).and (pP G)))
    (fun G => Sum.elim (outputWalls G) (Sum.elim (tripleWalls G) (L G))) F h
  cases d with
  | five l m n u v w =>
    exact (Case.impossible ⟨a,l,m,n,u,v,w⟩ b c (fun i => q (.inl i))
      (fun i => q (.inr (.inl i)))).elim
  | four l m n u v t g z =>
    exact ⟨r,s,a,l,m,n,u,v,⟨t,g,z⟩,p,fun i => q (.inr (.inr i))⟩

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.impossible
#print axioms Rank41.Radial.Quint.reduction
