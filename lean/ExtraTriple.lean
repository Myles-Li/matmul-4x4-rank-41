import ExtraBill
import PolesTriple

/-! # At least thirty-three degrees are needed in the projected kernel -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r}

namespace Arc
variable (f : Arc s)


variable {J : Finset (Fin 40)}

def along : Trajectory r := ⟨f.a,f.b,f.z,f.u,f.v,f.d,f.line,f.curve,f.degree⟩

theorem three (e : Eligible (entries r.A) (entries r.N)) (full : Function.Surjective (s.Z f.v))
    (four : J.card = 4) (k : J ∈ f.due) : f.Pays J (f.d-3) := by
  obtain ⟨p,t,h⟩ := f.due_iff.mp k
  obtain ⟨i,n,x⟩ := f.label h full
  have test (w : ℂ) (u v : T) : pairing p.C (syn r (f.u w)
      (read r (r.panel (f.a+w • f.b) u) * read r (r.panel (f.a+w • f.b) v))) = 0 := by
    have y := s.product_value f.trial.g.cov (f.finite w) _ (r.panel_off f.trial.g.cov (f.a+w • f.b) u) v
    obtain ⟨m,a⟩ := s.H_row f.trial.g.cov f.trial.ready (f.finite w) v
    rw [r.panel_mul _ _ _ m,a,vecMulVec_zero,map_zero,Split.Z,LinearMap.comp_apply,
      Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at y
    exact (orthMat_iff _ _).mp (s.lost_iff.mp h) _ (Submodule.mem_sup_right y)
  obtain ⟨q⟩ := quartet_exists f.along f.trial.g.cov e four p ⟨⟨i,p.support n x⟩,x⟩ test
  exact q.payment

theorem tight_bill (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (peak : Peak r f.b) (e : Eligible (entries r.A) (entries r.N))
    {x : ℕ} (basis : BasisCost f x) :
    finrank ℂ s.Result * f.d ≤ f.d + x ∨
      finrank ℂ s.Result * f.d ≤ 9 * (f.d-3) + x := by
  have full := f.full fp fq peak
  by_cases small : f.due.card ≤ 1
  · left
    exact (f.bill fp fq peak (fun _ => f.simple full) basis).trans
      (Nat.add_le_add_right ((Nat.mul_le_mul_right _ small).trans (one_mul _).le) _)
  right
  apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (f.due_cap e)) _)
  apply f.bill fp fq peak _ basis
  intro J h
  obtain ⟨K,k,ne⟩ : ∃ K ∈ f.due, J ≠ K := by
    by_contra! bad
    apply small
    apply le_trans (Finset.card_le_card (show f.due ⊆ {J} from
      fun u m => Finset.mem_singleton.mpr (bad u m).symm))
    simp
  obtain ⟨p,_⟩ := f.due_iff.mp h
  obtain ⟨q,_⟩ := f.due_iff.mp k
  exact f.three e full (p.exact_four q (by decide) f.trial.g.cov e ne) h

theorem expensive (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (peak : Peak r f.b) (e : Eligible (entries r.A) (entries r.N))
    {x : ℕ} (basis : BasisCost f x) : 33 ≤ x := by
  have d := f.degree
  have t := Nat.mul_le_mul_right f.d f.at_least
  rcases f.tight_bill fp fq peak e basis with h|h <;> omega

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.three
#print axioms Rank41.Extra.Arc.expensive
