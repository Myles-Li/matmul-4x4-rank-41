import ExtraCrossLabel

/-! # Local division of a difference by one of the two summands -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem local_difference {u v : ℂ → ℂ} {x y : ℂ} {d : ℕ}
    (p : Runs u d x) (q : Runs v d y) (a c : ℂ) :
    DivAt (fun t => u t - c * v t) u a ∨ DivAt (fun t => u t - c * v t) v a := by
  induction d generalizing u v with
  | zero =>
    by_cases h : v a = 0
    · left
      refine ⟨_,_,Curve.const 1,Curve.const 1,one_ne_zero,Eventually.of_forall fun t => ?_⟩
      dsimp only
      rw [q.at_zero t,← q.at_zero a,h,mul_zero,sub_zero]
    exact Or.inr ⟨_,_,q.curve,p.curve.sub ((Curve.const c).smul q.curve),h,
      Eventually.of_forall fun _ => mul_comm _ _⟩
  | succ d ih =>
    by_cases n : u a = 0
    · by_cases m : v a = 0
      · obtain ⟨f,b,e⟩ := p.diff a
        obtain ⟨g,k,l⟩ := q.diff a
        simp only [n,m,sub_zero,smul_eq_mul] at e l
        rcases ih b k with ⟨r,s,h,j,nz,w⟩|⟨r,s,h,j,nz,w⟩
        · left
          refine ⟨r,s,h,j,nz,?_⟩
          filter_upwards [w] with t ht
          rw [e,l]
          linear_combination (t-a)*ht
        right
        refine ⟨r,s,h,j,nz,?_⟩
        filter_upwards [w] with t ht
        rw [e,l]
        linear_combination (t-a)*ht
      exact Or.inr ⟨_,_,q.curve,p.curve.sub ((Curve.const c).smul q.curve),m,
        Eventually.of_forall fun _ => mul_comm _ _⟩
    exact Or.inl ⟨_,_,p.curve,p.curve.sub ((Curve.const c).smul q.curve),n,
      Eventually.of_forall fun _ => mul_comm _ _⟩

end Rank41.Extra

#print axioms Rank41.Extra.local_difference
