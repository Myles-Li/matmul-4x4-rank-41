import SectionLimit

/-! # The only remaining support split at forty terms -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

variable {T : Submodule ℂ Mat4} {z y w : V}

open Pencil
variable [DecidableEq ι]

abbrev opposite (F : Square ℂ ι) (s : Finset ι) := other F (ground F s) s

theorem has_column (t : 0 < finrank ℂ (fiber T z)) : z ∈ carrier T := by
  obtain ⟨u,h,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show fiber T z ≠ ⊥ from fun e => t.ne (Submodule.finrank_eq_zero.mpr e).symm)
  exact outer_in_carrier n h

theorem ground_small (D : Submodule ℂ V) (hz : z ∈ D) (nz : z ≠ 0) (yz : y ⬝ᵥ z = 0)
    (hw : w ∈ D) (ny : y ⬝ᵥ w ≠ 0) (d : finrank ℂ D = 2) :
    D ⊓ perp y ≤ ray z := by
  have lt : D ⊓ perp y < D := lt_of_le_of_ne inf_le_left (fun e => by
    have t : w ∈ D ⊓ perp y := e.symm ▸ hw
    exact ny t.2)
  have bound := Submodule.finrank_lt_finrank_of_lt lt
  have l : ray z ≤ D ⊓ perp y := (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨hz,yz⟩
  exact (Submodule.eq_of_le_of_finrank_le l (by
    rw [show finrank ℂ (ray z) = 1 from finrank_span_singleton nz]
    exact Nat.le_of_lt_succ (bound.trans_eq d))).ge

theorem support_limit (h : Correct F) (n : Fintype.card ι ≤ 40) (s : Finset ι)
    (o : Outside (walls F) y) (nz : z ≠ 0) (yz : y ⬝ᵥ z = 0)
    (lo : 2 ≤ finrank ℂ (fiber (freeInputs F s) z))
    (large : 6 ≤ finrank ℂ (opposite F s) + finrank ℂ (fiber (freeInputs F s) z))
    (edge : ground F s ⊓ perp y ≤ ray z →
      7 ≤ finrank ℂ (opposite F s) + finrank ℂ (fiber (freeInputs F s) z)) :
    Fintype.card ι = 40 ∧ finrank ℂ (opposite F s) +
      finrank ℂ (fiber (freeInputs F s) z) = 6 ∧ Thirty := by
  let T := freeInputs F s
  let e := finrank ℂ (fiber T z)
  have small : e ≤ 4 := (fiber T z).finrank_le.trans dimV.le
  obtain ⟨w,nw,g⟩ := second_fiber o s nz
  have zw := not_ray yz nw
  have hz := has_column (Nat.lt_of_lt_of_le (by decide : 0 < 2) lo)
  have hw := has_column (Nat.lt_of_lt_of_le (by decide : 0 < 2) (lo.trans g))
  obtain ⟨p,l⟩ := two_carrier hz hw nz zw
  have d : 2 ≤ finrank ℂ (ground F s) := p.ge.trans (Submodule.finrank_mono l)
  have t : 2*e ≤ finrank ℂ (sectionAt T (ray z ⊔ ray w)) := by
    rw [two_mul]
    exact (Nat.add_le_add le_rfl g).trans (section_size T nz zw)
  have ub : finrank ℂ (opposite F s) + 4*finrank ℂ (ground F s) ≤ 16 :=
    dim_other _ _ _
  by_cases a : finrank ℂ (ground F s) = 2
  · have k := edge (ground_small _ hz nz yz hw nw a)
    apply False.elim
    apply no_plane h n a s lo small _ k
    rw [iso_ground]
    exact t.trans (Submodule.finrank_mono inf_le_left)
  have dim : finrank ℂ (ground F s) = 3 := by
    apply (show ∀ e k d : ℕ, e ≤ 4 → 6 ≤ k+e → 2 ≤ d → d ≠ 2 →
        k+4*d ≤ 16 → d = 3 by intros; omega) e _ _ small large d a ub
  exact third_info h n s dim p l lo small t large

end Rank41.Restriction

#print axioms Rank41.Restriction.support_limit
