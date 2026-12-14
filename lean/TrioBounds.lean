import TrioCrop

/-! # The four possible boundary counts and an inequality after removing labels -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}


def Boundary (d t n : ℕ) :=
  (d = 5 ∧ t = 5 ∧ n = 23) ∨ (d = 4 ∧ t = 4 ∧ n = 20) ∨
  (d = 4 ∧ t = 5 ∧ n = 21) ∨ (d = 4 ∧ t = 5 ∧ n = 22)

theorem arithmetic (d s t n m x y : ℕ)
    (p : 4 ≤ d) (q : d ≤ 6) (u : 3 ≤ s) (v : t + s = 8)
    (i : 20 ≤ m + d) (j : n + m = 38) (l : OriginalTable s x)
    (r : OriginalTable d y) (f : x + 8 = m + 2 + d) (g : y+t = n) :
    Boundary d t n := by
  unfold Boundary
  obtain ⟨⟨_,_,a,b,c,e⟩,w,_⟩ := l
  obtain ⟨⟨_,_,h,k,_,_⟩,o,z⟩ := r
  by_cases p₁ : 7 ≤ s
  · have := c p₁
    have := o p
    omega
  by_cases p₂ : 5 ≤ s
  · have ua := a p₂
    have ub := o p
    omega
  by_cases p₃ : 6 ≤ d
  · have := z p₃
    omega
  by_cases p₄ : 5 ≤ d
  · have := h p₄
    by_cases p₅ : 4 ≤ s
    · have := w p₅
      omega
    exact .inl (by omega)
  have := o p
  by_cases p₅ : 4 ≤ s
  · have := w p₅
    exact .inr (.inl (by omega))
  exact .inr (.inr (by omega))

namespace Trio
variable (a : Trio r s h k)

abbrev boundary := Boundary (finrank ℂ a.remaining) (rk (a.control a.otherSet)) a.otherSet.card

theorem cases_left (p : Augmented r.F r.y) : a.boundary := by
  obtain ⟨x,y,l,t,e,g⟩ := a.tables
  rw [a.chosen_card] at e
  exact arithmetic _ _ _ _ _ _ _ (a.four p) a.six a.saved_three
    (a.total a.otherSet) a.twenty a.other_card l t e g

theorem extension {I : Finset (Fin 40)} (b : I ⊆ a.otherSet) :
    ∃ x v, OriginalTable v x ∧ rk (a.control I) + v = 8 ∧
      x + I.card ≤ 32 + finrank ℂ a.remaining := by
  obtain ⟨x,y,l,_,w,_⟩ := original_split (reflect_correct r.F r.correct) (by simp) a.D_dim I
  have j : ann a.D = a.outerPlane := ann_ann _
  rw [j] at w
  have e := isolated_dim (reflect r.F).transpose a.outerPlane Iᶜ
  rw [a.outer_dim] at e
  have n := I.card_compl_add_card
  rw [Fintype.card_fin] at n
  have h : isolated (reflect r.F).transpose a.outerPlane Iᶜ ≤ a.remaining := by
    intro M m
    obtain ⟨p,k⟩ := (isolated_iff _ _ _ _).mp m
    apply (isolated_iff _ _ _ _).mpr
    exact ⟨p,fun i q => k i (Finset.mem_compl.mpr fun t => Finset.mem_compl.mp (b t) q)⟩
  have d := Submodule.finrank_mono h
  exact ⟨x,_,l,a.total I,by omega⟩

end Trio

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.arithmetic
#print axioms Rank41.Radial.Quint.Trio.cases_left
#print axioms Rank41.Radial.Quint.Trio.extension
