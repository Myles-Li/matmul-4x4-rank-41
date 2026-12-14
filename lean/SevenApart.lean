import SevenPlane
import PlaneGeometry

/-! # Two complementary planes force twelve independent matrices -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv


variable {W : Submodule ℂ Mat4} {D E : Submodule ℂ V}

def Rich (W : Submodule ℂ Mat4) (D : Submodule ℂ V) :=
  Plane.Two D ∧ 6 ≤ finrank ℂ (W ⊓ columnsIn D : Submodule ℂ Mat4)

theorem Rich.meet (d : Rich W D) (e : Rich W E) (h : finrank ℂ W ≤ 10) :
    ¬ Disjoint D E := by
  obtain ⟨M,a,b,n⟩ := cross_nonzero
    (show W ⊓ columnsIn D ≤ W from inf_le_left) (show W ⊓ columnsIn E ≤ W from inf_le_left)
    (h.trans_lt ((by decide : 10 < 6 + 6).trans_le (Nat.add_le_add d.2 e.2)))
  intro l
  apply n
  apply Matrix.mulVec_injective
  funext v
  rw [zero_mulVec]
  exact Submodule.disjoint_def.mp l _ (a.2 v) (b.2 v)

theorem not_broad (h : finrank ℂ W ≤ 10)
    (p : ∀ H : Submodule ℂ V, H ≠ ⊤ → ∀ a : V, a ≠ 0 →
      ∃ D, Rich W D ∧ ¬ D ≤ H ∧ a ∉ D) : False := by
  obtain ⟨v,n⟩ := exists_ne (0 : V)
  obtain ⟨D,d,_,_⟩ := p ⊥ bot_ne_top v n
  have dx : D ≠ ⊤ := by
    intro k
    have u : finrank ℂ D = 2 := d.1
    rw [k,finrank_top,dimV] at u
    contradiction
  obtain ⟨E,e,c,_⟩ := p D dx v n
  have ne : D ≠ E := fun z => c z.ge
  have r := Plane.meet_line d.1 e.1 ne (d.meet e h)
  have k := Plane.meet_three d.1 e.1 ne (d.meet e h)
  obtain ⟨a,m,l⟩ := Submodule.exists_mem_ne_zero_of_ne_bot r.ne
  obtain ⟨U,u,z,q⟩ := p (D ⊔ E) (by intro i;rw [i,finrank_top,dimV] at k;contradiction) a l
  have j := (Plane.meet_outside u.1 z (u.meet d h) le_sup_left).1
  have y := (Plane.meet_outside u.1 z (u.meet e h) le_sup_right).1
  have w : U ⊓ D ≤ D ⊓ E := le_inf inf_le_right ((j.trans y.symm).le.trans inf_le_right)
  exact q ((r.unique w (Plane.meet_ne (u.meet d h))).ge m).1

end Rank41.Seven

#print axioms Rank41.Seven.not_broad
