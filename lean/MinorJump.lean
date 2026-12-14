import MinorCapacity

/-! # No second multiplier next to a faithful physical family -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter


open Extn Poles Pencil Restriction
variable {r : Radial 40} {b z : V} {B C : r.pairSpace}

theorem never_zero (r : Radial 40) (i : Fin 40) : r.F.right i ≠ 0 := by
  intro e
  obtain ⟨k,G,p,h⟩ := shrink r.F {i} (by
    intro j hj A B
    rw [Finset.mem_singleton.mp hj,e,LinearMap.zero_apply,mul_zero,zero_smul])
  have a := lower40 _ G (fun A B => (h A B).trans (r.correct A B))
  rw [Finset.card_singleton,Fintype.card_fin] at p
  omega

theorem mismatch (g : r.Covered) (sm : finrank ℂ r.simult ≤ 13)
    (free : FreeRow r.y b) (hb : B ∈ r.onPlane b) (hc : C ∈ r.onPlane b)
    (p : r.family b B = 0) (l : LinearIndependent ℂ (squares r b))
    (o : Outside (Minor.walls r.F) r.y) (k : Sharp r.F z) (nz : z ≠ 0)
    (m : z ∈ domain r.y b) (f : LinearPencil.Free (r.shot b B) (r.shot b C)) : False := by
  let U := (r.thin b).map (visiblePart r (batch r B C))
  have a := price_and_size g sm free hb hc f p
  change finrank ℂ (joint r b B C) + finrank ℂ U ≤ 9 at a
  have d := domain_dim (r := r) r.g.toFrame.right_ne free
  have v (x) (h : x ∈ domain r.y b) : LinearMap.range (Cub.reads r.F (batch r B C) x) ≤ U :=
    visible_at _ h
  have low : 7 ≤ finrank ℂ (joint r b B C) := by
    have t := LinearPencil.growth f (U := ⊤) (W := joint r b B C)
      (by rw [finrank_top,dimT]; decide) (fun x _ => Submodule.mem_sup_left ⟨x,rfl⟩)
      (fun x _ => Submodule.mem_sup_right ⟨x,rfl⟩)
    rwa [finrank_top,dimT] at t
  have y := two_price r.correct k nz o d inf_le_left m ⟨U,by omega,v⟩
  have first : 8 ≤ finrank ℂ (joint r b B C) := by
    by_contra! bad
    have t : 10 ≤ (batch r B C).card := price g l f 5 (by omega)
    omega
  have w := one_price r.correct k d m ⟨U,by omega,v⟩
  have second : 9 ≤ finrank ℂ (joint r b B C) := by
    by_contra! bad
    have t : 6 ≤ (batch r B C).card := price g l f 4 (by omega)
    omega
  have t : 3 ≤ (batch r B C).card := price g l f 3 (by omega)
  have h : U = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (batch r B C).card by omega)
  apply never_zero r i
  apply k.sees
  intro x
  have q : Cub.reads r.F (batch r B C) z x ∈ U := v z m ⟨_,rfl⟩
  rw [h,Submodule.mem_bot] at q
  exact test_zero.mp q i hi

end Rank41.Minor

#print axioms Rank41.Minor.mismatch
