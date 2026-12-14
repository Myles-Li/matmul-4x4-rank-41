import FiberFlip

/-! # Costs on three inner coordinates -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

variable {T : Submodule ℂ Mat4}

def ThreeTable (t r : ℕ) := (5 ≤ t → 18 ≤ r) ∧ (6 ≤ t → 20 ≤ r) ∧
  (7 ≤ t → 20 ≤ r) ∧ (8 ≤ t → 22 ≤ r) ∧ (9 ≤ t → 24 ≤ r) ∧
  (10 ≤ t → 26 ≤ r) ∧ (11 ≤ t → 28 ≤ r)

theorem three_costs (c : CorrectOn F T) (d : finrank ℂ D = 3) (col : T ≤ columnsIn D) :
    ThreeTable (finrank ℂ T) (Fintype.card ι) := by
  have helper (u : Table (finrank ℂ T) (Fintype.card ι)) (s : finrank ℂ T ≤ 8) :
      ThreeTable (finrank ℂ T) (Fintype.card ι) := by
    unfold Table at u
    unfold ThreeTable
    omega
  obtain ⟨x,hx,nx,p⟩ := regular F D T (by omega)
  by_cases m : fiber T x = ⊥
  · obtain ⟨G,U,P,q,l,u,v⟩ := drop c col hx nx m
    have t : finrank ℂ P = 2 := by omega
    have a := (plane_costs q t l).1
    have b := Submodule.finrank_mono l
    rw [columns_dim,t,u] at b
    rw [u] at a
    exact helper a b
  have b := block_bound D _ T col (pool_contains F T c)
  rw [d] at b
  by_cases small : finrank ℂ (pool F) = 2
  · exact helper (side_table c small) (by omega)
  obtain ⟨y,h⟩ := p (Nat.pos_of_ne_zero (fun e => m (Submodule.finrank_eq_zero.mp e)))
  have a := h.budget c
  have f := output_floor F
  have u := fiber_bound F D T c col hx nx
  have j := h.tests c (by omega)
  have w := (pool F).finrank_le.trans dimV.le
  rw [d] at u a
  unfold ThreeTable
  omega

end Rank41.Restriction

#print axioms Rank41.Restriction.three_costs
