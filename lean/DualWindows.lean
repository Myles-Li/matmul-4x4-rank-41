import DualShift

/-! # Counting test matrices in windows of four successive steps -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


theorem slice_codim {A B S : Submodule ℂ Mat4} (l : A ≤ B)
    (T : End ℂ Mat4) (m : ∀ x ∈ S, T x ∈ B) :
    finrank ℂ S + finrank ℂ A ≤ finrank ℂ (S ⊓ A.comap T : Submodule ℂ Mat4) + finrank ℂ B := by
  let L := (A.mkQ.comp T).domRestrict S
  let R := A.mkQ.domRestrict B
  have k : (LinearMap.ker L).map S.subtype = S ⊓ A.comap T := by
    ext x
    constructor
    · rintro ⟨v,h,rfl⟩
      exact ⟨v.property,(Submodule.Quotient.mk_eq_zero A).mp h⟩
    rintro ⟨a,b⟩
    exact ⟨⟨_,a⟩,(Submodule.Quotient.mk_eq_zero A).mpr b,rfl⟩
  have j : (LinearMap.ker R).map B.subtype = A := by
    ext x
    constructor
    · rintro ⟨v,h,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero A).mp h
    exact fun h => ⟨⟨_,l h⟩,(Submodule.Quotient.mk_eq_zero A).mpr h,rfl⟩
  have e : LinearMap.range L ≤ LinearMap.range R := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨T x.val,m _ x.property⟩,rfl⟩
  have a := L.finrank_range_add_finrank_ker
  have b := R.finrank_range_add_finrank_ker
  have c := Submodule.finrank_mono e
  have d := congrArg (fun H : Submodule ℂ Mat4 => finrank ℂ H) j
  rw [← k,Submodule.finrank_map_subtype_eq]
  change finrank ℂ ((LinearMap.ker R).map B.subtype) = finrank ℂ A at d
  rw [Submodule.finrank_map_subtype_eq] at d
  omega

abbrev secondPanel := r.firstPanel ⊓ r.firstPanel.comap r.nextTest
abbrev thirdPanel := r.secondPanel ⊓ r.secondPanel.comap r.nextTest

theorem window_size (g : r.Covered) (e : finrank ℂ r.E = 3) (j : finrank ℂ r.J ≤ 5) :
    7 ≤ finrank ℂ r.thirdPanel := by
  have a := slice_codim (S := r.firstPanel) r.first_sub r.nextTest (fun _ => r.test_panel g)
  have b := slice_codim (S := r.secondPanel) (show r.secondPanel ≤ r.firstPanel from inf_le_left)
    r.nextTest (fun _ h => h.2)
  have m := r.panel_size
  have t : finrank ℂ r.J + finrank ℂ r.firstPanel = 16 := orthMat_dim _
  exact (show ∀ j u x y z : ℕ, j ≤ 5 → 3+u=16 → j+x=16 → x+x ≤ y+u → y+y ≤ z+x →
    7 ≤ z by intros; omega) _ _ _ _ _ j (e ▸ m) t a b

abbrev Display := r.thirdPanel × Fin 4
def window (s : r.Display) : Mat4 :=
  let C := s.1.val
  ![C,r.nextTest C,r.nextTest (r.nextTest C),r.nextTest (r.nextTest (r.nextTest C))] s.2

abbrev retained := Submodule.span ℂ (Set.range r.window)

theorem saved (x : r.thirdPanel) (i : Fin 4) : r.window (x,i) ∈ r.retained :=
  Submodule.subset_span ⟨_,rfl⟩

theorem window_stable (large : 7 ≤ finrank ℂ r.thirdPanel) (b : finrank ℂ r.retained ≤ 9)
    {C} (h : C ∈ r.thirdPanel) : r.nextTest C ∈ r.thirdPanel := by
  let W := r.retained
  have t : r.thirdPanel ≤ W := fun x hx => r.saved ⟨x,hx⟩ 0
  by_contra bad
  have m : r.nextTest (r.nextTest C) ∉ r.secondPanel := fun p => bad ⟨h.2,p⟩
  have p : r.nextTest (r.nextTest (r.nextTest C)) ∉ r.firstPanel := fun p => m ⟨h.2.2,p⟩
  have a : r.thirdPanel < W ⊓ r.secondPanel :=
    lt_of_le_of_ne (le_inf t inf_le_left) (fun e =>
      bad (e.ge ⟨r.saved ⟨C,h⟩ 1,h.2⟩))
  have x : W ⊓ r.secondPanel < W ⊓ r.firstPanel :=
    lt_of_le_of_ne (inf_le_inf_left _ inf_le_left) (fun e =>
      m (e.ge (show r.nextTest (r.nextTest C) ∈ W ⊓ r.firstPanel from
        ⟨r.saved ⟨C,h⟩ 2,h.2.2⟩)).2)
  have z : W ⊓ r.firstPanel < W := lt_of_le_of_ne inf_le_left
    (fun e => p (e.ge (show r.nextTest (r.nextTest (r.nextTest C)) ∈ W from r.saved ⟨C,h⟩ 3)).2)
  exact (show ∀ a b c d : ℕ, 7 ≤ a → a < b → b < c → c < d → d ≤ 9 → False
    by intros; omega) _ _ _ _ large (Submodule.finrank_lt_finrank_of_lt a)
      (Submodule.finrank_lt_finrank_of_lt x) (Submodule.finrank_lt_finrank_of_lt z) b

end Rank41.Radial

#print axioms Rank41.Radial.window_size
#print axioms Rank41.Radial.window_stable
