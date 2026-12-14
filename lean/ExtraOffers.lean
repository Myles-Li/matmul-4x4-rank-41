import ExtraInexpensive

/-! # Choosing independent rows in increasing order of weight -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Arc
variable (f : Arc s)

def Offers (t : ℂ) (n m : ℕ) :=
  ∀ U : Submodule ℂ V, finrank ℂ U ≤ n → ∃ i, f.weight i ≤ m ∧ f.rowChoice t i ∉ U

def Group (t : ℂ) (n m : ℕ) :=
  ∃ k : Fin n → Pick, LinearIndependent ℂ (f.rowChoice t ∘ k) ∧ ∑ i, f.weight (k i) ≤ m

variable {f} {t : ℂ} {n m d : ℕ}

theorem start {i : Fin 6} (h : wt i = 0) (z : f.rowChoice t (i,none) ≠ 0) :
    f.Group t 1 (f.d-1) := by
  refine ⟨fun _ => (i,none),?_,?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c k j
    rw [Fintype.sum_unique] at k
    rw [Subsingleton.elim j default]
    exact (smul_eq_zero.mp k).resolve_right z
  simp [weight,h]

theorem Group.step (h : f.Group t n m) (p : f.Offers t n d) : f.Group t (n+1) (m+d) := by
  obtain ⟨k,a,c⟩ := h
  obtain ⟨i,b,e⟩ := p (Submodule.span ℂ (Set.range (f.rowChoice t ∘ k)))
    (by rw [finrank_span_eq_card a,Fintype.card_fin])
  let l : Fin (n+1) → Pick := Fin.cons i k
  have r : f.rowChoice t ∘ l = Fin.cons (f.rowChoice t i) (f.rowChoice t ∘ k) := by
    funext j
    cases j using Fin.cases <;> simp [l]
  refine ⟨l,r.symm ▸ a.finCons e,?_⟩
  rw [Fin.sum_univ_succ]
  simp only [l,Fin.cons_zero,Fin.cons_succ]
  exact (Nat.add_le_add b c).trans_eq (Nat.add_comm _ _)

theorem Group.matrix (h : f.Group t 4 m) :
    ∃ k, (f.layout k t).det ≠ 0 ∧ ∑ i, f.weight (k i) ≤ m := by
  obtain ⟨k,a,c⟩ := h
  have e : f.layout k t = (Pi.basisFun ℂ (Fin 4)).toMatrix (f.rowChoice t ∘ k) := by
    ext i j
    simp [layout,Basis.toMatrix_apply]
  refine ⟨k,?_,c⟩
  rw [e]
  exact volume_ne (Pi.basisFun ℂ (Fin 4)) a

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.Group.matrix
#print axioms Rank41.Extra.Arc.Group.step
#print axioms Rank41.Extra.Arc.start
