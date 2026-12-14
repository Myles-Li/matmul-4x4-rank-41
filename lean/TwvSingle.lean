import TwvFlatLift

/-! # Passing a one-column compatible tensor to the one-column obstruction -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


def NoColumn (r : Radial n) : Prop :=
  ∀ (z : V), z ≠ 0 → ∀ (u : Words n) (R : Mat4 →ₗ[ℂ] V),
    (∃ M, OpenSlot r.F r.i r.j M ∧ R M ≠ 0) →
    (∀ M, OpenSlot r.F r.i r.j M → M *ᵥ z = 0 →
      diag r.F M u = ev r.F r.i r.j (vecMulVec z (R M))) →
    (∀ M, OpenSlot r.F r.i r.j M →
      raw r.F M (diag r.F M u) = (2 : ℂ) • vecMulVec (M *ᵥ z) (R M)) → False

theorem single_conflict (s : NoColumn r) {z : V} (nz : z ≠ 0) {w : Datum n}
    (p : Plain r.F r.i r.j w) (t : Compatible r.F r.i r.j (rowTerm z w))
    (R : Mat4 →ₗ[ℂ] V) (read : ∀ M, decodeRow r.F M w = R M)
    (ne : ∃ M, OpenSlot r.F r.i r.j M ∧ R M ≠ 0) : False := by
  obtain ⟨u,h⟩ := t.2.2
  refine s z nz u R ne ?_ ?_
  · intro M o m
    rw [h _ o,blocks_term,stack_term,m,map_zero,add_zero,read]
  intro M o
  rw [h _ o,blocks_term,stack_term,map_add,raw_ev r.correct o,p.raw_eq o,
    mul_vecMulVec,read,two_smul]

namespace Frame
variable (t : Frame r)

theorem nonzero_row {u : r.pairSpace} (nu : u ≠ 0) :
    ∃ M, OpenSlot r.F r.i r.j M ∧ t.coreRow M u ≠ 0 := by
  by_contra! no
  have x := no _ (Slc.X_open r)
  have p := no _ (Slc.P_open r)
  unfold X at x
  unfold P at p
  rw [t.core_y] at x p
  apply nu
  apply t.row_inj
  rw [map_zero]
  exact Prod.ext x p

theorem single_obstruction (h : NoColumn r) {z : V} (nz : z ≠ 0)
    {u : r.pairSpace} (nu : u ≠ 0) (hu : ∀ c, t.res (t.A c u) = 0)
    (l : Compatible r.F r.i r.j (rowTerm z (t.base u))) : False :=
  single_conflict h nz ((t.plain_iff u).mpr hu) l (t.coreRow.flip u)
    (fun M => t.base_decode M u) (t.nonzero_row nu)

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.single_conflict
#print axioms Rank41.Twv.Frame.single_obstruction
