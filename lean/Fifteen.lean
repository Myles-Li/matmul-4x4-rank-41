import ProfileBounds

/-! Sections 16, 18, 19, 20 and 21. Numerical restrictions in the two
orientations are kept separate. All geometric inputs are explicit. -/
namespace Rank41.Profile

variable {p q : Profile}

def Saturated (p : Profile) : Prop :=
  p.e < 2 * p.r ∧ p.r < p.e ∧ p.n + 3*p.e = 22 + 2*p.r ∧
    p.g + 2*p.e = 8 + 2*p.r

structure TwoSided (p : Profile) : Prop extends Radial 38 p where
  graph3 : p.r = 3 → p.e = 3 → 17 ≤ p.n → p.f ≤ 6
  graph4 : p.r = 4 → p.e = 4 → 16 ≤ p.n → p.f ≤ 6
  sat : Saturated p → p.f + 3*p.r ≤ 3*p.e

structure Full (p : Profile) : Prop extends TwoSided p where
  full_sat : ¬ Saturated p
  graph4' : p.r = 4 → p.e = 4 → 16 ≤ p.n → False
  graph5 : p.r = 4 → p.e = 5 → 14 ≤ p.n → False
  complete : 2 ≤ p.r → p.f < 3*p.r
  plane : p.n = 12 → p.f ≤ p.e
  binary : p.f ≤ 6 → p.g + p.e + p.r ≤ 12
  eq_binary : p.f ≤ 6 → p.g + p.e + p.r = 12 → p.e < p.r+4 →
    p.f = 6 ∧ 5 ≤ p.e

theorem high_small (h : TwoSided p) (hn : 16 ≤ p.n) : p.f ≤ 6 := by
  obtain ⟨⟨⟨_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_,t⟩,h3,h4,sat⟩ := h
  by_contra! big
  by_cases a : p.r = 4
  · have := h4 a (by omega) hn
    omega
  by_cases b : p.e = 3
  · have he := t
    have hn17 : 17 ≤ p.n := by
      by_contra! small
      have := he (by omega)
      omega
    have := h3 (by omega) b hn17
    omega
  · have ss : Saturated p := by unfold Saturated; omega
    have := sat ss
    omega

theorem full_small (h : Full p) : p.f ≤ 6 := by
  by_cases high : 16 ≤ p.n
  · exact high_small h.toTwoSided high
  obtain ⟨⟨⟨⟨_,_⟩,_,_,_,_,_,_,_,_,_,_,mov,col,_⟩,_,_,_⟩,_,_,g5,_,plane,_,_⟩ := h
  have := col (by omega)
  by_cases a : p.n = 12
  · have := plane a
    omega
  by_cases b : p.n = 13
  · have := mov (by omega)
    omega
  by_contra! bad
  exact g5 (by omega) (by omega) (by omega)

def HighCase (p : Profile) : Prop :=
  (p.f = 4 ∧ p.g = 4) ∨ (p.f = 5 ∧ (p.g = 5 ∨ p.g = 6)) ∨
  (p.f = 6 ∧ p.r = 3 ∧ p.e = 3 ∧ p.g = 5 ∧ p.n = 16)

/-- High input to the two-parameter argument and cubic calculation. -/
theorem high_cases (h : Full p) (hn : 16 ≤ p.n) : HighCase p := by
  have hs := full_small h
  have hb := h.binary hs
  obtain ⟨⟨⟨⟨_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,_,_⟩,sa,g4,_,co,_,_,eq⟩ := h
  have e3 : p.e ≤ 3 := by
    by_contra! he
    by_cases a : p.r = 4
    · exact g4 a (by omega) hn
    exact sa (by unfold Saturated; omega)
  have e2 : 2 ≤ p.e := by omega
  have hco := co
  have cap : p.g+p.e+p.r < 12 := by
    by_contra! ha
    have := eq hs (by omega) (by omega)
    omega
  by_cases low : p.r < 2
  · omega
  have := hco (by omega)
  unfold HighCase
  omega

theorem opposite_small (h : TwoSided q)
    (test : ReverseTest (q.f-2) q.g) : q.n ≤ 15 := by
  by_contra! big
  have f6 := high_small h big
  have g := reverse_le (by omega) test
  obtain ⟨⟨⟨_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_,e⟩,_,_,_⟩ := h
  have := e (by omega)
  omega

def Fifteen (p : Profile) : Prop :=
  p.g + 2 = p.f ∧
  ((p.n = 12 ∧ p.f = p.e ∧
      ((p.e = 2 ∧ 1 ≤ p.r ∧ p.r ≤ 2) ∨
       (p.e = 3 ∧ 1 ≤ p.r ∧ p.r ≤ 3) ∨
       (p.e = 4 ∧ 2 ≤ p.r ∧ p.r ≤ 4) ∨
       (p.e = 5 ∧ p.r = 3))) ∨
   (p.n = 13 ∧ p.f = p.e + 1 ∧
      ((p.e = 3 ∧ 2 ≤ p.r ∧ p.r ≤ 3) ∨
       (p.e = 4 ∧ 2 ≤ p.r ∧ p.r ≤ 4))) ∨
   (p.n = 14 ∧ p.f = 6 ∧ p.r = 3 ∧ p.e = 4))

set_option maxHeartbeats 500000 in
theorem fifteen_of_small (h : Full p) (hn : p.n ≤ 15)
    (test : ReverseTest (p.f-2) p.g) : Fifteen p := by
  have hs := full_small h
  have hb := h.binary hs
  have g := reverse_le (by omega) test
  have f2 := h.labels
  have row := h.rows
  have re := h.row_le
  have pair := h.pair_le
  have nr := h.ker
  have lb := h.eval
  have ub := h.vert'
  have col' := h.col hn
  have band : p.g+p.e+p.r < 12 ∨ (p.f = 6 ∧ 5 ≤ p.e) := by
    by_cases g0 : p.g+p.e+p.r < 12
    · exact Or.inl g0
    · exact Or.inr (h.eq_binary hs (by omega) (by omega))
  by_cases a : p.n = 12
  · have close := h.plane a
    have fe : p.f = p.e := by omega
    have gg : p.g + 2 = p.f := by omega
    refine ⟨gg, Or.inl ⟨a,fe,?_⟩⟩
    by_cases e : p.e = 2
    · exact Or.inl ⟨e,by omega,by omega⟩
    refine Or.inr ?_
    by_cases f : p.e = 3
    · exact Or.inl ⟨f,by omega,by omega⟩
    refine Or.inr ?_
    by_cases i : p.e = 4
    · exact Or.inl ⟨i,by omega,by omega⟩
    exact Or.inr ⟨by omega,by omega⟩
  by_cases b : p.n = 13
  · have more := h.moving (by omega)
    have fe : p.f = p.e + 1 := by omega
    have gg : p.g + 2 = p.f := by omega
    have n5 : p.e ≠ 5 := by
      intro e5
      apply h.full_sat
      unfold Saturated
      omega
    refine ⟨gg, Or.inr (Or.inl ⟨b,fe,?_⟩)⟩
    by_cases e : p.e = 3
    · exact Or.inl ⟨e,by omega,by omega⟩
    exact Or.inr ⟨by omega,by omega,by omega⟩
  have e4 : p.e ≤ 4 := by
    by_contra! bad
    exact h.graph5 (by omega) (by omega) (by omega)
  have := h.complete (by omega)
  exact ⟨by omega, Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega⟩)⟩

/-- Only the high cases of the full orientation need geometric exclusion.
In the opposite orientation the test is enough. -/
theorem to_fifteen (h : Full p) (k : TwoSided q)
    (high : 16 ≤ p.n → HighCase p → False)
    (pair : q.n ≤ 15 → ReverseTest (p.f-2) p.g)
    (pair' : p.n ≤ 15 → ReverseTest (q.f-2) q.g) : Fifteen p := by
  have hn : p.n ≤ 15 := by
    by_contra! e
    exact high e (high_cases h e)
  exact fifteen_of_small h hn (pair (opposite_small k (pair' hn)))

end Rank41.Profile

#print axioms Rank41.Profile.to_fifteen
