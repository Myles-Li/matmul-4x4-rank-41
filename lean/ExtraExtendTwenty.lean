import ExtraSpare

/-! # Adding a moving column to the twenty squares -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Arc
variable (f : Arc s)

theorem extend_twenty (o : Omit s f.b) {x : ℂ → Words 40} {d : ℕ} {v : Words 40} {a : ℂ}
    (h : Runs x d v) (z : ∀ t, s.Z (f.u t) (x t) = 0)
    (i : LinearIndependent ℂ (f.restrictedAt o a))
    (j : coordinateMap s.restᶜ (x a) ∉ Submodule.span ℂ (Set.range (f.restrictedAt o a))) :
    f.BasisCost (26+d) := by
  let p (t : ℂ) := Sum.elim (f.kept o t) (fun _ : Unit => x t)
  let l : o.Kept ⊕ Unit → Words 40 := Sum.elim (fun i => squares r f.b i.val) (fun _ => v)
  let e : o.Kept ⊕ Unit → ℕ := Sum.elim (fun i => price i.val) (fun _ => d)
  have t : ∑ i, e i = 26 + d := by
    simp only [Fintype.sum_sum_type,e,Sum.elim_inl,Sum.elim_inr,o.total]
    simp
  rw [← t]
  refine f.cheap (p := p) (v := l) (by rw [Fintype.card_sum,o.card]; rfl) ?_ ?_ ⟨a,?_⟩
  · rintro (i|u)
    · exact f.squares_runs i.val
    exact h
  · rintro b (i|u)
    · exact s.square f.trial (f.finite b) _
    exact z _
  have q : coordinateMap s.restᶜ ∘ p a =
      Sum.elim (f.restrictedAt o a) (fun _ : Unit => coordinateMap s.restᶜ (x a)) := by
    funext u
    cases u <;> rfl
  rw [q]
  exact append_one (U := Submodule.span ℂ (Set.range (f.restrictedAt o a))) i (fun i => Submodule.subset_span ⟨i,rfl⟩) j

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.extend_twenty
