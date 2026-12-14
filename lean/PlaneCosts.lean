import OuterExtra
import SupportCaps

/-! # A cost table for an inner plane, with output rank retained -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Filter Motion


variable {ι : Type} [Fintype ι] {G : Square ℂ ι} {D : Submodule ℂ V}
    {T : Submodule ℂ Mat4} {x y : V}

theorem output_floor (G : Square ℂ ι) : 4 * finrank ℂ (pool G) ≤ rk (out G) :=
  covers_block (pool G) (LinearMap.range (out G)) (fun a _ hw => hw a)

theorem output_ceiling (G : Square ℂ ι) : rk (out G) ≤ Fintype.card ι := by
  simpa [Word] using (out G).finrank_range_le

theorem tangent_cost (c : CorrectOn G T) (d : 2 ≤ finrank ℂ D) (col : T ≤ columnsIn D) :
    ∃ a : ℕ, finrank ℂ T + finrank ℂ (pool G) ≤ finrank ℂ (pool G) * finrank ℂ D + a ∧
    (1 ≤ a → rk (out G) + 4 * finrank ℂ D ≤ Fintype.card ι + 4) ∧
    (2 ≤ a → rk (out G) + 4 * finrank ℂ D ≤ Fintype.card ι + 2) ∧
    (3 ≤ a → rk (out G) + 4 * finrank ℂ D ≤ Fintype.card ι) := by
  obtain ⟨x,hx,nx,p⟩ := regular G D T (by omega)
  refine ⟨finrank ℂ (fiber T x),fiber_bound G D T c col hx nx,?_⟩
  by_cases z : 0 < finrank ℂ (fiber T x)
  · obtain ⟨y,t⟩ := p z
    have a := t.budget c
    have b := t.tests c d
    exact (show ∀ l f k r : ℕ, l+k ≤ r+4 → (2 ≤ f → 2 ≤ k ∧ (3 ≤ f → 4 ≤ k)) →
        (1 ≤ f → l ≤ r+4) ∧ (2 ≤ f → l ≤ r+2) ∧ (3 ≤ f → l ≤ r)
        by intros; omega) _ _ _ _ a b
  omega

def Table (t r : ℕ) := (3 ≤ t → 12 ≤ r) ∧ (4 ≤ t → 14 ≤ r) ∧
    (5 ≤ t → 18 ≤ r) ∧ (6 ≤ t → 20 ≤ r) ∧ (7 ≤ t → 24 ≤ r) ∧ (8 ≤ t → 26 ≤ r)

theorem plane_costs (c : CorrectOn G T) (d : finrank ℂ D = 2) (col : T ≤ columnsIn D) :
    Table (finrank ℂ T) (Fintype.card ι) ∧
    (4 ≤ finrank ℂ T → Fintype.card ι < 16 →
      finrank ℂ (pool G) = 2 ∧ rk (out G) + 6 ≤ Fintype.card ι) ∧
    (6 ≤ finrank ℂ T → Fintype.card ι ≤ 20 →
      finrank ℂ (pool G) = 3 ∧ rk (out G) + 8 ≤ Fintype.card ι) := by
  have eight (t : 8 ≤ finrank ℂ T) : 26 ≤ Fintype.card ι := by
    have e := Submodule.eq_of_le_of_finrank_le col (by rw [columns_dim,d]; exact t)
    rw [e] at c
    exact inner_cost G D c d.ge
  obtain ⟨a,h,u,v,w⟩ := tangent_cost c d.ge col
  have b := block_bound D _ T col (pool_contains G T c)
  have f := output_floor G
  have l := output_ceiling G
  have m := (pool G).finrank_le.trans dimV.le
  rw [d] at h u v w b
  unfold Table
  omega

end Rank41.Restriction

#print axioms Rank41.Restriction.plane_costs
