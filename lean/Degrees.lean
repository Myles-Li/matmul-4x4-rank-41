import Mathlib.Tactic.ByContra
import Mathlib.Data.Nat.Basic

/-! Section 72. Degree estimates with multiplicities.
No square-free or irreducibility condition is used in the summation.
All the geometric estimates used by the argument are explicit. -/

namespace Rank41.Curve

structure Component where
  a : ℕ
  b : ℕ
  n₀ : ℕ
  n₁ : ℕ

namespace Component
variable (d : Component)
def points := d.n₀ + d.n₁
def gain (a : ℕ) := if 2 ≤ a then 2 else 0
def cost (a : ℕ) := if a = 1 then 1 else (3*a+1)/2

/-- Three rows, including the exceptional line comparison. -/
def ThreeRows : Prop :=
  ∃ r : ℕ, d.a + 6*d.b = 6*d.n₀ + 5*d.n₁ + 2*r ∧
    (2 ≤ d.a → 6 ≤ d.a+d.n₁) ∧ (d.a = 1 → d.n₁ ≠ 1)

/-- The ordinary polar part for 38 labels, before adding the exceptional layers. -/
def Poles (v : ℕ) : Prop :=
  v = 0 ∨ (v ≤ d.b ∧ (2 ≤ d.a → v < d.b)) ∨
    v + 2 * cost d.a ≤ 2*d.b

def FourRows : Prop :=
  d.b ≤ 2 ∨ ∃ ρ v : ℕ, ρ ≤ 14*d.n₀ + 12*d.n₁ + v ∧
    ((16*d.b ≤ 28*d.a + ρ ∧ v ≤ 2*d.b) ∨
     (12*d.b + 3*d.n₀ + 2*d.n₁ + gain d.a ≤ 28*d.a + ρ ∧ d.Poles v))

/-- Vertical lines count once in the pure point budget. -/
def Geometric : Prop :=
  (d.a = 0 ∧ d.b = 1 ∧ d.points = 1) ∨
  (1 ≤ d.a ∧ (d.ThreeRows ∨ d.FourRows))

theorem no_three (ha : 1 ≤ d.a) (h4 : d.a ≤ 4) (p : d.points ≤ 1) :
    ¬d.ThreeRows := by
  rintro ⟨r,eq,hi,lo⟩
  unfold points at p
  by_cases h : 2 ≤ d.a
  · have := hi h
    omega
  have := lo (by omega)
  omega

/-- The table is written as 2a plus a single bonus in degrees three and four. -/
theorem horizontal (ha : 1 ≤ d.a) (h4 : d.a ≤ 4) (p : d.points ≤ 1)
    (g : d.Geometric) :
    d.b ≤ 2*d.a + (if 3 ≤ d.a then 1 else 0) + d.points := by
  have n3 := d.no_three ha h4 p
  rcases g with ⟨h,_,_⟩|⟨_,g|g⟩
  · omega
  · exact (n3 g).elim
  unfold points at *
  rcases g with b|⟨ρ,v,c,⟨i,j⟩|⟨i,j⟩⟩
  · omega
  · omega
  unfold gain at i
  unfold Poles cost at j
  split at i <;> split at j <;> split <;> omega

theorem component_bound (h4 : d.a ≤ 4) (p : d.points ≤ 1) (g : d.Geometric) :
    3*d.b ≤ 7*d.a + 3*d.points := by
  by_cases ha : 1 ≤ d.a
  · have := d.horizontal ha h4 p g
    split at this <;> omega
  · rcases g with ⟨_,_,_⟩|⟨_,_⟩ <;> omega

end Component

def total (f : Component → ℕ) (ds : List Component) : ℕ := (ds.map f).sum

/-- Each component appears once for each unit of its multiplicity. -/
theorem sum_bound (ds : List Component) (g : ∀ d ∈ ds, d.Geometric)
    (a : total Component.a ds ≤ 4) (p : total Component.points ds ≤ 1) :
    3 * total Component.b ds ≤ 7 * total Component.a ds + 3 * total Component.points ds := by
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    have hd := d.component_bound (by omega) (by omega) (g d (by simp))
    have ht := ih (fun e he => g e (List.mem_cons_of_mem _ he)) (by omega) (by omega)
    omega

theorem two_points (ds : List Component) (g : ∀ d ∈ ds, d.Geometric)
    (a : total Component.a ds = 4) (b : total Component.b ds = 11) :
    2 ≤ total Component.points ds := by
  by_contra! h
  have := sum_bound ds g (by omega) (by omega)
  omega

end Rank41.Curve
#print axioms Rank41.Curve.two_points
#print axioms Rank41.Curve.Component.horizontal
