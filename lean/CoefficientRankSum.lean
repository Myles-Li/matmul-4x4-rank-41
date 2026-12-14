import RectangularCompletion

/-! The first coefficient rank sum, starting from a rectangular formula.
Regrouping the six elementary matrix indices makes the target an identity
matrix of size m*n*p. Each summand factors through its first coefficient. -/

namespace CoefficientRankSum

open RectangularCompletion Module

variable {K : Type*} [Field K] {m n p : ℕ} {ι : Type*} [Fintype ι]

abbrev Paths (m n p : ℕ) := Fin m × Fin n × Fin p

def first (F : Formula K m n p ι) (i : ι) : Mat K m n :=
  fun a b => F.left i (Matrix.single a b 1)

def second (F : Formula K m n p ι) (i : ι) : Mat K n p :=
  fun a b => F.right i (Matrix.single a b 1)

/-- The third table is written in cyclic trace orientation. -/
def Brent (A : ι → Mat K m n) (B : ι → Mat K n p) (C : ι → Mat K p m) : Prop :=
  ∀ u a q s t b, ∑ i, A i u q * B i s t * C i b a =
    (if u = a then 1 else 0) * (if q = s then 1 else 0) * (if t = b then 1 else 0)

theorem brent_of_formula (F : Formula K m n p ι) (correct : ∀ A B, F.eval A B = A * B) :
    Brent (first F) (second F) (fun i => (F.output i).transpose) := by
  intro u a q s t b
  have h := congrArg (fun C : Mat K m p => C a b)
    (correct (Matrix.single u q 1) (Matrix.single s t 1))
  simp only [Formula.eval, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  calc
    _ = (Matrix.single u q (1 : K) * Matrix.single s t (1 : K)) a b := h
    _ = _ := by
      by_cases h₀ : u = a <;> by_cases h₁ : s = q <;> by_cases h₂ : t = b <;>
        simp [Matrix.mul_apply,Matrix.single_apply,h₀,h₁,h₂]

theorem Brent.rotate {A : ι → Mat K m n} {B : ι → Mat K n p} {C : ι → Mat K p m}
    (h : Brent A B C) : Brent B C A := by
  intro s q t b a u
  calc
    _ = ∑ i, A i u q * B i s t * C i b a := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [h]
      by_cases h₀ : u = a <;> by_cases h₁ : q = s <;> by_cases h₂ : t = b <;>
        simp_all [eq_comm]

private def liftOut (B : ι → Mat K n p) (i : ι) :
    Matrix (Paths m n p) (Fin m) K := fun r a =>
  if r.1 = a then B i r.2.1 r.2.2 else 0

private def liftIn (C : ι → Mat K p m) (i : ι) :
    Matrix (Fin n) (Paths m n p) K := fun b c =>
  if b = c.2.1 then C i c.2.2 c.1 else 0

private theorem regroup {A : ι → Mat K m n} {B : ι → Mat K n p} {C : ι → Mat K p m}
    (h : Brent A B C) : ∑ i, liftOut (m := m) B i * A i * liftIn (n := n) C i = 1 := by
  classical
  ext ⟨u,s,t⟩ ⟨a,q,b⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, liftOut, liftIn, ite_mul, mul_ite,
    zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  calc
    _ = ∑ i, A i u q * B i s t * C i b a := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [h]
      by_cases h₀ : u = a <;> by_cases h₁ : s = q <;> by_cases h₂ : t = b <;>
        simp [Matrix.one_apply,h₀,h₁,h₂,eq_comm]

private theorem rank_add_bound {T : Type*} [Fintype T] (M N : Matrix T T K) :
    (M+N).rank ≤ M.rank + N.rank := by
  let S := LinearMap.range M.mulVecLin
  let U := LinearMap.range N.mulVecLin
  have inc : LinearMap.range (M+N).mulVecLin ≤ S ⊔ U := by
    rintro _ ⟨x,rfl⟩
    change (M+N).mulVec x ∈ S ⊔ U
    rw [Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨x,rfl⟩
  have a := Submodule.finrank_mono inc
  have b := Submodule.finrank_sup_add_finrank_inf_eq S U
  change finrank K (LinearMap.range (M+N).mulVecLin) ≤ finrank K S + finrank K U
  omega

/-- Valid for every exact formula and all finite rectangular dimensions,
including formulas with repeated or zero coefficients. -/
theorem Brent.rank_sum {A : ι → Mat K m n} {B : ι → Mat K n p} {C : ι → Mat K p m}
    (hBrent : Brent A B C) : m*n*p ≤ ∑ i, (A i).rank := by
  classical
  let Y := fun i => liftOut (m := m) B i * A i * liftIn (n := n) C i
  have term (i : ι) : (Y i).rank ≤ (A i).rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have bound (s : Finset ι) : (∑ i ∈ s, Y i).rank ≤ ∑ i ∈ s, (A i).rank := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (rank_add_bound _ _).trans (Nat.add_le_add (term i) ih)
  have h := bound Finset.univ
  rw [show ∑ i, Y i = 1 from regroup hBrent, Matrix.rank_one] at h
  simpa [Paths,Nat.mul_assoc] using h

/-- All three lower bounds follow directly from ordinary matrix
multiplication, with no conditions on coefficient ranks or supports. -/
theorem all_rank_sums (F : Formula K m n p ι) (correct : ∀ A B, F.eval A B = A * B) :
    m*n*p ≤ ∑ i, (first F i).rank ∧ m*n*p ≤ ∑ i, (second F i).rank ∧
    m*n*p ≤ ∑ i, (F.output i).rank := by
  have h := brent_of_formula F correct
  refine ⟨h.rank_sum,?_,?_⟩
  · simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h.rotate.rank_sum
  · simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Matrix.rank_transpose] using
      h.rotate.rotate.rank_sum

/-- Numerical alternatives used before a pencil is selected. -/
def SlotBudget (M : Fin 39 → Mat K 4 4) : Prop :=
  9 ≤ (Finset.univ.filter (fun i => 1 < (M i).rank)).card ∧
  ((∀ i, (M i).rank ≤ 2) → 25 ≤ (Finset.univ.filter (fun i => 1 < (M i).rank)).card)

private theorem budget_of_sum (M : Fin 39 → Mat K 4 4) (hs : 64 ≤ ∑ i, (M i).rank) :
    SlotBudget M := by
  classical
  have bound (k : ℕ) (hk : ∀ i, (M i).rank ≤ 1+k) :
      64 ≤ 39 + (Finset.univ.filter (fun i => 1 < (M i).rank)).card * k := by
    calc
      64 ≤ ∑ i, (M i).rank := hs
      _ ≤ ∑ i : Fin 39, (1 + if 1 < (M i).rank then k else 0) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : 1 < (M i).rank
        · simpa [h] using hk i
        · simpa [h] using Nat.le_of_not_gt h
      _ = _ := by simp [Finset.sum_add_distrib,Finset.sum_ite]
  constructor
  · have h := bound 3 (fun i => by simpa using (M i).rank_le_card_width)
    omega
  · intro h
    have := bound 1 h
    omega

theorem slot_budgets_at_39 (F : Formula K 4 4 4 (Fin 39))
    (correct : ∀ A B, F.eval A B = A * B) :
    SlotBudget (first F) ∧ SlotBudget (second F) ∧ SlotBudget F.output := by
  obtain ⟨h₁,h₂,h₃⟩ := all_rank_sums F correct
  exact ⟨budget_of_sum _ h₁,budget_of_sum _ h₂,budget_of_sum _ h₃⟩

end CoefficientRankSum

#print axioms CoefficientRankSum.Brent.rank_sum
#print axioms CoefficientRankSum.all_rank_sums
#print axioms CoefficientRankSum.slot_budgets_at_39
