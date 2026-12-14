import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Basic

/-! Sections 8 to 21. All geometric inputs to the numerical reductions are
listed as inequalities. This module proves their arithmetic consequences. -/
namespace Rank41

structure Profile where
  f : ℕ
  r : ℕ
  e : ℕ
  g : ℕ
  n : ℕ
  deriving DecidableEq, Repr

namespace Profile
variable {m : ℕ} {p q : Profile}

/-- m is the number of active labels. The variables u, c, δ have
been eliminated from the inequalities by addition, without Nat subtraction. -/
structure Radial (m : ℕ) (p : Profile) : Prop where
  rows : 1 ≤ p.r ∧ p.r ≤ 4
  row_le : p.r ≤ p.e
  pair_le : p.f ≤ 3*p.r
  ker : 12 ≤ p.n
  labels : 40 ≤ p.f + m
  eval : p.n + 24 + p.e ≤ p.g + m
  vert : p.n + 32 + 4*p.e ≤ m + 16 + 4*p.r
  vert' : p.n + 32 + 3*p.e ≤ m + 16 + 2*p.r
  orth : p.g + 80 ≤ 2*(p.f + m)
  diag : p.g + 2*p.e ≤ 8 + 2*p.r
  gmax : p.g ≤ 7
  moving : p.n ≤ 13 → p.f ≤ p.e + 1
  col : p.n ≤ 15 → p.f + 2 ≤ 2*p.e
  col16 : p.n = 16 → p.f ≤ 2*p.e

/-- The two graph cases and the four-slice test at active length ≤ 37. -/
structure Tests (m : ℕ) (p : Profile) : Prop extends Radial m p where
  graph5 : p.r = 4 → p.e = 5 → p.n + 32 = m + 9 → p.f ≤ 3
  graph4 : p.r = 4 → p.e = 4 → m + 11 ≤ p.n + 32 → False
  four : p.r = 3 → p.e = 3 → m + 12 ≤ p.n + 32 → p.f ≤ 6

theorem active_ge_37 (h : Tests m p) : 37 ≤ m := by
  obtain ⟨⟨⟨_,_⟩,_,_,_,_,_,_,_,_,_,_,a,b,c⟩,_,d,_⟩ := h
  by_cases ha : p.n ≤ 13
  · have := a ha
    omega
  by_cases hb : p.n ≤ 15
  · have := b hb
    omega
  by_cases hc : p.n = 16
  · have := c hc
    by_contra! hlt
    exact d (by omega) (by omega) (by omega)
  · omega

theorem at_37 (h : Tests 37 p) :
    p.f ≤ 6 ∧ p.f < p.g + 3 ∧
    (16 ≤ p.n → p.f = 6 ∧ p.g = 6 ∧
     ((p.r = 2 ∧ p.e = 2 ∧ p.n = 17) ∨
      (p.r = 2 ∧ p.e = 3 ∧ p.n = 16) ∨
      (p.r = 3 ∧ p.e = 3 ∧ p.n = 16))) := by
  obtain ⟨⟨⟨_,_⟩,_,_,_,_,_,_,_,_,_,_,a,b,c⟩,d,i,j⟩ := h
  by_cases ha : p.n ≤ 13
  · have := a ha
    omega
  by_cases hb : p.n ≤ 15
  · have := b hb
    by_cases he : p.e ≤ 4
    · omega
    have := d (by omega) (by omega) (by omega)
    omega
  by_cases hc : p.n = 16
  · have := c hc
    by_cases he : p.e ≤ 3
    · omega
    exact (i (by omega) (by omega) (by omega)).elim
  · by_cases he : p.e ≤ 2
    · omega
    have := j (by omega) (by omega) (by omega)
    omega

/-- Numerical part of the projective test. The strict inequality on
the kernel dimension is supplied by the geometric intersection. -/
def ReverseTest (c g : ℕ) : Prop :=
  ∃ ρ h j l : ℕ, l + ρ = g ∧ ρ ≤ c ∧ l ≤ 2*j ∧ j+h ≤ c ∧
    g+2*ρ ≤ h+2*c ∧ (0 < l → l+h < c)

theorem reverse_le {c g : ℕ} (hc : c ≤ 4) (H : ReverseTest c g) : g ≤ c := by
  obtain ⟨ρ,h,j,l,a,b,d,e,f,i⟩ := H
  by_cases l0 : 0 < l
  · have := i l0
    omega
  · omega

/-- At equality in the unrestricted tangent inequalities, all the
intermediate ranks are determined. -/
theorem tangent_eq {ρ h j l : ℕ} (hl : l + ρ = 6) (hlj : l ≤ 2*j)
    (hj : j+h ≤ 3) (hr : 6+2*ρ ≤ h+6) :
    ρ = 0 ∧ h = 0 ∧ j = 3 ∧ l = 6 := by omega

theorem active_eq_38 (hm : m ≤ 38) (a : Tests m p) (b : Tests m q)
    (pair : q.n ≤ 15 → ReverseTest (p.f+m-40) p.g)
    (pair' : p.n ≤ 15 → ReverseTest (q.f+m-40) q.g)
    (block : m = 37 → p.f = 6 → p.g = 6 → q.f = 6 → q.g = 6 → False) :
    m = 38 := by
  have low := active_ge_37 a
  by_cases h : m = 37
  · subst m
    obtain ⟨fp,gp,pp⟩ := at_37 a
    obtain ⟨fq,gq,qq⟩ := at_37 b
    have hp : 16 ≤ p.n := by
      by_contra! bad
      have e := reverse_le (by omega) (pair' (by omega))
      have := b.labels
      omega
    have hq : 16 ≤ q.n := by
      by_contra! bad
      have e := reverse_le (by omega) (pair (by omega))
      have := a.labels
      omega
    exact (block rfl (pp hp).1 (pp hp).2.1 (qq hq).1 (qq hq).2.1).elim
  · omega

end Profile
end Rank41
#print axioms Rank41.Profile.active_eq_38
#print axioms Rank41.Profile.tangent_eq
