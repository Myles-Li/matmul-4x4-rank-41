import ExtraLowStart

/-! # Three constrained rows with a prescribed cost -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open scoped Classical
def movingCost (x : T) : ℕ := if head x = 0 then 0 else 1

theorem cost_le (x : T) : movingCost x ≤ 1 := by unfold movingCost; split <;> decide

namespace Face
variable (p : Face s)

def ThreeRows (b : V) (L : T →ₗ[ℂ] V) (n m : ℕ) :=
  ∃ k : Fin n → T, LinearIndependent ℂ (L ∘ k) ∧ (∀ i, k i ∈ Set.range (p.base b)) ∧
    ∑ i, movingCost (k i) ≤ m

variable {p} {L : T →ₗ[ℂ] V} {n m : ℕ}

theorem ThreeRows.step (a : p.ThreeRows b L n m) (h : n < 3)
    (g : 3 ≤ finrank ℂ (Submodule.span ℂ (Set.range (L ∘ p.base b)))) :
    p.ThreeRows b L (n+1) (m+1) := by
  obtain ⟨k,u,v,c⟩ := a
  obtain ⟨i,hi⟩ : ∃ i, L (p.base b i) ∉ Submodule.span ℂ (Set.range (L ∘ k)) := by
    by_contra! bad
    have x : Submodule.span ℂ (Set.range (L ∘ p.base b)) ≤
        Submodule.span ℂ (Set.range (L ∘ k)) :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact bad i)
    have d := g.trans (Submodule.finrank_mono x)
    rw [finrank_span_eq_card u,Fintype.card_fin] at d
    exact h.not_ge d
  let l : Fin (n+1) → T := Fin.cons (p.base b i) k
  have e : L ∘ l = Fin.cons (L (p.base b i)) (L ∘ k) := by
    funext j
    cases j using Fin.cases <;> simp [l]
  refine ⟨l,e.symm ▸ u.finCons hi,?_,?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => exact ⟨i,rfl⟩
    | succ j => simp only [l,Fin.cons_succ]; exact v j
  rw [Fin.sum_univ_succ]
  simp only [l,Fin.cons_zero,Fin.cons_succ]
  exact (Nat.add_le_add (cost_le _) c).trans_eq (Nat.add_comm _ _)

variable (p)

theorem pick_three (g : 3 ≤ finrank ℂ (Submodule.span ℂ (Set.range (L ∘ p.base b))))
    (u : ℕ) (h : u = 3 ∨ (u = 2 ∧ L (p.base b 0) ≠ 0)) : p.ThreeRows b L 3 u := by
  rcases h with rfl|⟨rfl,z⟩
  · have a : p.ThreeRows b L 0 0 :=
      ⟨Fin.elim0,linearIndependent_empty_type,fun i => Fin.elim0 i,by simp⟩
    exact ((a.step (by decide) g).step (by decide) g).step (by decide) g
  have a : p.ThreeRows b L 1 0 := by
    refine ⟨fun _ => p.base b 0,?_,fun _ => ⟨0,rfl⟩,?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c k i
      rw [Fintype.sum_unique] at k
      rw [Subsingleton.elim i default]
      exact (smul_eq_zero.mp k).resolve_right z
    have m : head (p.base b 0) = 0 := by rw [base_head]; exact low_slot 5 (by decide)
    simp [movingCost,m]
  exact (a.step (by decide) g).step (by decide) g

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.pick_three
