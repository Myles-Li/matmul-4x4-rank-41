import ExtraTwenty

/-! # One more column is available in the projected kernel -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Arc
variable (f : Arc s) (o : Omit s f.b)

def kept (t : ℂ) (i : o.Kept) := squares r (f.a+t • f.b) i.val
def restrictedAt (t : ℂ) := coordinateMap s.restᶜ ∘ f.kept o t

theorem general_kept : ∀ᶠ t : ℂ in cofinite, LinearIndependent ℂ (f.restrictedAt o t) := by
  let v (i : o.Kept) := coordinateMap s.restᶜ (squares r f.b i.val)
  let d (i : o.Kept) := price i.val
  have a (i) : Runs (fun t => f.restrictedAt o t i) (d i) (v i) :=
    (f.squares_runs i.val).map _
  obtain ⟨t,h⟩ := leading_free (p := f.restrictedAt o) a o.twenty
  exact regular_independence (p := f.restrictedAt o) a h

theorem spare (t : ℂ) :
    ∃ x, s.Z (f.u t) x = 0 ∧
      coordinateMap s.restᶜ x ∉ Submodule.span ℂ (Set.range (f.restrictedAt o t)) := by
  by_contra! no
  let A := s.Z (f.u t)
  let D := coordinateMap s.restᶜ
  have i : (LinearMap.ker A).map D ≤ Submodule.span ℂ (Set.range (f.restrictedAt o t)) := by
    rintro _ ⟨x,m,rfl⟩
    exact no _ m
  have w := (Submodule.finrank_mono i).trans
    (finrank_span_le_card (R := ℂ) (Set.range (f.restrictedAt o t)))
  rw [Set.toFinset_card] at w
  have v := w.trans ((Fintype.card_range_le _).trans o.card.le)
  have u := Twv.balance (LinearMap.ker A) D
  have m := Submodule.finrank_mono (inf_le_right :
    LinearMap.ker A ⊓ LinearMap.ker D ≤ LinearMap.ker D)
  have a := A.finrank_range_add_finrank_ker
  have c := (LinearMap.range A).finrank_le
  have z := s.result_dim f.trial.circuit
  have h := dim_off s.restᶜ
  rw [Finset.card_compl,Fintype.card_fin] at h
  have e : s.rest.card = 2 + s.block.card := by
    rw [Split.rest,Finset.card_union_of_disjoint s.active_block,f.trial.two]
  change 40 - s.rest.card + finrank ℂ (LinearMap.ker D) = 40 at h
  rw [show finrank ℂ (Words 40) = 40 by simp [Words,Word]] at a
  have k := Nat.add_le_add v m
  have l : finrank ℂ (LinearMap.ker A) ≤ 20 + finrank ℂ (LinearMap.ker D) :=
    u.ge.trans k
  have t1 := Nat.add_le_add c l
  have t2 := Nat.add_le_add_left (a.ge.trans t1) (40 - s.rest.card)
  have e1 : 40 - s.rest.card + (finrank ℂ s.Result + (20 + finrank ℂ (LinearMap.ker D))) =
      finrank ℂ s.Result + 20 + 40 := by omega
  rw [e1] at t2
  omega

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.spare
#print axioms Rank41.Extra.Arc.general_kept
