import Crosses
import LineProjection

/-! # Selection in the rank-two case -/

noncomputable section
namespace Rank41.Plane
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type}

structure Pool (S : Finset ι) (P : ι → Sub) : Prop where
  two : ∀ i ∈ S, Two (P i)
  outside : ∀ H : Sub, finrank ℂ H = 3 → ∃ i ∈ S, ¬ P i ≤ H
  away : ∀ (s : Finset ι) {u : V}, u ≠ 0 → (∀ i ∈ S, i ∉ s → u ∈ P i) → 8 ≤ s.card
  cap : ∀ (H : Sub) (s : Finset ι), Two H → (∀ i ∈ s, P i ≤ H) → s.card ≤ 8

theorem Pool.spread {S : Finset ι} {P Q : ι → Sub} (p : Pool S P) (q : Pool S Q) :
    Spread (fun i : ↥S => P i) (fun i : ↥S => Q i) := by
  classical
  refine ⟨fun i => p.two _ i.property,?_,?_⟩
  · intro H d
    obtain ⟨i,hi,ne⟩ := p.outside H d
    exact ⟨⟨i,hi⟩,ne⟩
  intro k L l sub
  let T := S.filter (fun i => Q i = Q k)
  have hk : k.val ∈ T := Finset.mem_filter.mpr ⟨k.property,rfl⟩
  have c := q.cap _ T (q.two _ k.property) fun i hi => (Finset.mem_filter.mp hi).2.le
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot l.ne
  by_contra! bad
  have v := p.away (T.erase k.val) nu (by
    intro i hi out
    by_cases e : i = k.val
    · subst i
      exact sub hu
    have ne : Q i ≠ Q k := fun h => out
      (Finset.mem_erase.mpr ⟨e,Finset.mem_filter.mpr ⟨hi,h⟩⟩)
    exact bad ⟨i,hi⟩ ne hu)
  rw [Finset.card_erase_of_mem hk] at v
  omega

variable [Fintype ι] (F : Square ℂ ι)

theorem row_pool (h : Correct F) (size : Fintype.card ι ≤ 40)
    (low : ∀ i, (first F i).rank ≤ 2) :
    Pool (highSet F) (fun i => rowSpace (first F i)) := by
  classical
  refine ⟨?_,?_,fun s _ nu => away_count F h size low s nu,
    fun H s d => plane_cap F H h size s d⟩
  · intro i hi
    exact (dimRows _).trans (le_antisymm (low i) ((in_high _ _).mp hi))
  · intro H d
    by_contra! bad
    have b := hyperplane_cap F H h size (highSet F) d bad
    have a := rank_two_count F h size low
    omega

theorem col_pool (h : Correct F) (size : Fintype.card ι ≤ 40)
    (low : ∀ i, (first F i).rank ≤ 2) :
    Pool (highSet F) (fun i => cols (first F i)) := by
  have eq : highSet (reflect F) = highSet F := by ext; simp [reflect_rank]
  have t := row_pool (reflect F) (reflect_correct F h) size
    (fun i => by rw [reflect_rank]; exact low i)
  simpa only [eq,reflect_first,rowSpace,Matrix.transpose_transpose] using t

end Rank41.Plane

#print axioms Rank41.Plane.Pool.spread
#print axioms Rank41.Plane.col_pool
