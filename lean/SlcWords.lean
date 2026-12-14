import SlcSpace

/-! # Passing between radial pairs and physical words -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv

variable {n : ℕ} {F : Square ℂ (Fin n)} {i j : Fin n}

theorem diag_record {M : Mat4} (h : OpenSlot F i j M) (B : Mat4) :
    diag F M (record F i j B) = send F M B := by
  funext k
  change F.left k M * ev F i j B k = F.left k M * F.right k B
  by_cases e : k = i ∨ k = j
  · rcases e with rfl | rfl
    · rw [h.1,zero_mul,zero_mul]
    · rw [h.2,zero_mul,zero_mul]
  simp [ev,e]

theorem commute (F : Square ℂ (Fin n)) (M N : Mat4) (w : Words n) :
    diag F M (diag F N w) = diag F N (diag F M w) :=
  funext fun _ => mul_left_comm _ _ _

theorem swap {M N B C : Mat4} {w : Words n}
    (m : OpenSlot F i j M) (l : OpenSlot F i j N)
    (e : diag F M w = record F i j B) (f : diag F N w = record F i j C) :
    send F M C = send F N B := by
  rw [← diag_record m,← f,commute,e,diag_record l]

theorem exchange (h : Correct F) {M N B C : Mat4} {w : Words n}
    (m : OpenSlot F i j M) (l : OpenSlot F i j N)
    (e : diag F M w = record F i j B) (f : diag F N w = record F i j C) :
    M * C = N * B := by
  rw [← recover _ h,swap m l e f,recover _ h]

variable (r : Radial n)

abbrev X_open : OpenSlot r.F r.i r.j r.X := ⟨r.g.ax,r.g.nx⟩
abbrev P_open : OpenSlot r.F r.i r.j r.P := ⟨r.pure.ap,r.pure.np⟩

theorem record_inj : Function.Injective (record r.F r.i r.j) := by
  intro B C e
  apply r.xinj
  rw [← diag_record (X_open r),← diag_record (X_open r),e]

theorem diag_inj (two : r.I.card = 2) {w : Words n} (h : active r.i r.j w)
    (z : diag r.F r.X w = 0) : w = 0 := by
  funext k
  by_cases e : r.F.left k r.X = 0
  · have l := Finset.eq_of_subset_of_card_le r.ij_subset (r.ij_size.symm ▸ two.le)
    have a := (mem_zeros _ _).mpr e
    change k ∈ r.I at a
    rw [← l,Finset.mem_insert,Finset.mem_singleton] at a
    exact a.elim (fun t => t.symm ▸ h.1) (fun t => t.symm ▸ h.2)
  exact (mul_eq_zero.mp (congrFun z k)).resolve_left e

def divide : Mat4 →ₗ[ℂ] Words n :=
  LinearMap.pi fun k => (r.F.left k r.X)⁻¹ • r.F.right k

theorem divide_active (B : Mat4) : active r.i r.j (divide r B) := by
  simp [active,divide,show r.F.left r.i r.X = 0 from r.g.ax,
    show r.F.left r.j r.X = 0 from r.g.nx]

theorem divide_at (two : r.I.card = 2) (B : Mat4) :
    diag r.F r.X (divide r B) = record r.F r.i r.j B := by
  funext k
  change r.F.left k r.X * ((r.F.left k r.X)⁻¹ * r.F.right k B) = ev r.F r.i r.j B k
  by_cases h : k = r.i ∨ k = r.j
  · rcases h with rfl | rfl
    · simp [ev,show r.F.left r.i r.X = 0 from r.g.ax]
    · simp [ev,show r.F.left r.j r.X = 0 from r.g.nx]
  have ne : r.F.left k r.X ≠ 0 := by
    intro e
    have l := Finset.eq_of_subset_of_card_le r.ij_subset (r.ij_size.symm ▸ two.le)
    have a : k ∈ r.I := (mem_zeros _ _).mpr e
    rw [← l,Finset.mem_insert,Finset.mem_singleton] at a
    exact h a
  rw [mul_inv_cancel_left₀ ne]
  simp [ev,h]

theorem divide_surface (two : r.I.card = 2) (g : r.Covered)
    (sm : finrank ℂ r.simult = 12) {b : V} {B : r.pairSpace} (k : B ∈ r.onPlane b)
    (a : V) : project r.F r.i r.j (diag r.F (r.surface b a) (divide r B.val)) = 0 := by
  have m := r.shot_simult g k (show r.shot b B (a,0,0) ∈ _ from ⟨_,rfl⟩)
  rw [Twv.full_kernel sm] at m
  obtain ⟨H,_,e⟩ := r.in_real.mp m
  have o : OpenSlot r.F r.i r.j (r.surface b a) := ⟨r.adjust_A _,r.adjust_N _⟩
  have q : send r.F r.X H = send r.F (r.surface b a) B.val := by
    simpa [shot_apply,panel_apply] using e
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨H,sub_eq_zero.mp (diag_inj r two ?_ ?_)⟩
  · have ac : active r.i r.j (record r.F r.i r.j H) := by simp [record,active,ev]
    simp [active,Twv.diag,o.1,o.2,ac.1,ac.2]
  rw [map_sub,commute r.F r.X (r.surface b a),divide_at r two,diag_record o,
    diag_record (X_open r),q,sub_self]

end Rank41.Slc

#print axioms Rank41.Slc.divide_surface
