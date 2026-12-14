import ExtraAddFourth

/-! # Selecting the four rows under the required degree bound -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s) (f : Arc s)

def Discount (f : Arc s) (m : ℕ) :=
  m ≤ 4 ∧ (f.d = 3 → m ≤ 2 ∨ (m ≤ 3 ∧ f.due = ∅))

theorem find_rows (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (el : Eligible (entries r.A) (entries r.N)) (peak : Peak r f.b)
    (p0 : p.Optimal f.b f.a) (high : Highest (s.H f.b f.v) f.a)
    (v : Broad s f.b) (endsOk : f.d = 3 → SelectedRows s f.b f.v ends (fun _ => f.a)) :
    ∀ᶠ t in cofinite, ∃ m k, Discount f m ∧ p.Chosen f t k m := by
  have three : ∀ᶠ t in cofinite, 3 ≤ finrank ℂ
      (Submodule.span ℂ (Set.range (f.takeRow t ∘ p.base (f.a+t • f.b)))) := by
    filter_upwards [p.offers_three f p0] with t h
    rwa [rk,p.core_range] at h
  have four := f.four_at high v
  by_cases d : f.d = 3
  · have cheap := p.low_start f (endsOk d)
    by_cases y : ∃ B : r.pairSpace, B.val *ᵥ p.v ≠ 0
    · filter_upwards [three,cheap,p.touched f y] with t h c x
      have hit : f.takeRow t (slot 4) ⬝ᵥ p.v ≠ 0 := by
        change vecMul f.b (f.response t 4) ⬝ᵥ p.v ≠ 0
        rwa [(f.extremes t).1]
      obtain ⟨k,u⟩ := add_fourth el (p.pick_three h 2 (Or.inr ⟨rfl,c⟩)) hit
      rw [show movingCost (slot 4) = 0 by simp [movingCost,low_slot 4 (by decide)]] at u
      exact ⟨_,k,⟨by decide,fun _ => Or.inl (by decide)⟩,u⟩

    push Not at y
    have no := p.no_due f fp fq el peak y
    filter_upwards [three,cheap,four] with t h c r
    obtain ⟨k,u⟩ := any_fourth el (p.pick_three h 2 (Or.inr ⟨rfl,c⟩)) r
    exact ⟨_,k,⟨by decide,fun _ => Or.inr ⟨by decide,no⟩⟩,u⟩
  filter_upwards [three,four] with t h r
  obtain ⟨k,u⟩ := any_fourth el (p.pick_three h 3 (Or.inl rfl)) r
  exact ⟨_,k,⟨by decide,fun e => (d e).elim⟩,u⟩

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.find_rows
