import ThirdColumn

/-! # Numerical consequences of the two support counts -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


theorem plane_count {a b t k e : ℕ} (l : OriginalTable t a) (r : OriginalTable k b)
    (s : 2 ≤ e) (m : e ≤ 4) (t8 : t ≤ 8) (k8 : k ≤ 8)
    (q : 2*e ≤ t) (v : 7 ≤ k+e) : 24 + t + k < a + b := by
  unfold OriginalTable Table at *
  omega

theorem third_count {a b t k m j e N : ℕ} (l : ThreeTable t a) (r : 4*k ≤ b)
    (s : 2 ≤ e) (f : e ≤ 4) (t12 : t ≤ 12) (k4 : k ≤ 4)
    (q : 2*e ≤ m) (v : 6 ≤ k+e) (u : m < t) (big : 12 ≤ t → 8 ≤ m)
    (j4 : j + 4 = a) (high : OriginalTable m j) (few : 8 ≤ m → b + 12 ≤ 8+t)
    (eq : N+t+k = a+b+16) (n : N ≤ 40) :
    N = 40 ∧ e = 4 ∧ t = 12 ∧ k = 2 ∧ a = 30 := by
  unfold ThreeTable at l
  unfold OriginalTable Table at high
  have u1 : 12 ≤ t → 30 ≤ a := by omega
  have u2 : 5 ≤ t → t+13 ≤ a := by omega
  have u3 : 6 ≤ m → t+16 ≤ a := by omega
  omega

end Rank41.Restriction

#print axioms Rank41.Restriction.plane_count
#print axioms Rank41.Restriction.third_count
