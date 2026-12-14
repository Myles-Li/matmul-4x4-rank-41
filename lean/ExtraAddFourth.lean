import ExtraPickThree

/-! # Choosing the last row outside the constrained three-space -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s) (f : Arc s)

def Chosen (a : ℂ) (k : Fin 4 → T) (m : ℕ) :=
  LinearIndependent ℂ (f.takeRow a ∘ k) ∧
  (∀ j, j ≠ 0 → k j ∈ Set.range (p.base (f.a+a • f.b))) ∧
  ∑ j, movingCost (k j) ≤ m

variable {p f} {a : ℂ}

theorem add_fourth (el : Eligible (entries r.A) (entries r.N))
    {m : ℕ} (q : p.ThreeRows (f.a+a • f.b) (f.takeRow a) 3 m)
    {x : T} (h : f.takeRow a x ⬝ᵥ p.v ≠ 0) :
    ∃ k, p.Chosen f a k (movingCost x + m) := by
  obtain ⟨l,i,r,c⟩ := q
  let L := f.takeRow a
  let k : Fin 4 → T := Fin.cons x l
  have s : Submodule.span ℂ (Set.range (L ∘ l)) ≤ perp p.v := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨o,e⟩ := r j
    rw [Function.comp_apply,← e]
    change p.v ⬝ᵥ vecMul f.b (p.panelRows f a o) = 0
    have u : p.panelRows f a o *ᵥ p.v = 0 :=
      p.narrow f.trial el (f.finite a) (f.line.free_at a) (p.base_zero f.trial el _ _)
    rw [dotProduct_comm,← dotProduct_mulVec,u,dotProduct_zero]
  have n : L x ∉ Submodule.span ℂ (Set.range (L ∘ l)) :=
    fun v => h ((dotProduct_comm _ _).trans (show p.v ⬝ᵥ L x = 0 from s v))
  have e : f.takeRow a ∘ k = Fin.cons (L x) (L ∘ l) := by
    funext j
    cases j using Fin.cases <;> simp [k,L]
  refine ⟨k,e.symm ▸ i.finCons n,?_,?_⟩
  · intro j y
    cases j using Fin.cases with
    | zero => contradiction
    | succ j => simp only [k,Fin.cons_succ]; exact r j
  rw [Fin.sum_univ_succ]
  simp only [k,Fin.cons_zero,Fin.cons_succ]
  exact Nat.add_le_add_left c _

theorem any_fourth (el : Eligible (entries r.A) (entries r.N))
    {m : ℕ} (q : p.ThreeRows (f.a+a • f.b) (f.takeRow a) 3 m)
    (l : 4 ≤ rk (f.takeRow a)) : ∃ k, p.Chosen f a k (1+m) := by
  have u : Function.Surjective (f.takeRow a) := LinearMap.range_eq_top.mp
    (Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,dimV]; exact l))
  obtain ⟨v,h⟩ := normalized_dot p.nv
  obtain ⟨x,rfl⟩ := u v
  obtain ⟨k,d,j,w⟩ := add_fourth el q (x := x) (by rw [dotProduct_comm,h]; exact one_ne_zero)
  exact ⟨k,d,j,w.trans (Nat.add_le_add_right (cost_le _) _)⟩

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.add_fourth
#print axioms Rank41.Extra.Face.any_fourth
