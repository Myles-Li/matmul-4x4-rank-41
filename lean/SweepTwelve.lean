import SweepSpread

/-! # Twelve independent matrices in the physical image -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


namespace Chart

include d in
theorem twelve {W : Submodule ℂ Mat4} (l : Captures t W) : 12 ≤ finrank ℂ W := by
  by_contra! z
  have h : finrank ℂ W ≤ 11 := Nat.le_of_lt_succ z
  have meet {D E : Submodule ℂ V} (d : Seven.Rich W D) (e : Seven.Rich W E) :
      ¬ Disjoint D E := by
    obtain ⟨M,a,b,n⟩ := cross_nonzero
      (show W ⊓ columnsIn D ≤ W from inf_le_left) (show W ⊓ columnsIn E ≤ W from inf_le_left)
      (h.trans_lt ((by decide : 11 < 6 + 6).trans_le (Nat.add_le_add d.2 e.2)))
    intro l
    apply n
    apply Matrix.mulVec_injective
    funext v
    rw [zero_mulVec]
    exact Submodule.disjoint_def.mp l _ (a.2 v) (b.2 v)
  have p := d.spread l
  obtain ⟨v,n⟩ := exists_ne (0 : V)
  obtain ⟨D,d,_,_⟩ := p ⊥ bot_ne_top v n
  have dx : D ≠ ⊤ := by
    intro k
    have u : finrank ℂ D = 2 := d.1
    rw [k,finrank_top,dimV] at u
    contradiction
  obtain ⟨E,e,c,_⟩ := p D dx v n
  have ne : D ≠ E := fun z => c z.ge
  have r := Plane.meet_line d.1 e.1 ne (meet d e)
  have k := Plane.meet_three d.1 e.1 ne (meet d e)
  obtain ⟨a,m,l⟩ := Submodule.exists_mem_ne_zero_of_ne_bot r.ne
  obtain ⟨U,u,z,q⟩ := p (D ⊔ E) (by intro i;rw [i,finrank_top,dimV] at k;contradiction) a l
  have j := (Plane.meet_outside u.1 z (meet u d) le_sup_left).1
  have y := (Plane.meet_outside u.1 z (meet u e) le_sup_right).1
  have w : U ⊓ D ≤ D ⊓ E := le_inf inf_le_right ((j.trans y.symm).le.trans inf_le_right)
  exact q ((r.unique w (Plane.meet_ne (meet u d))).ge m).1

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.twelve
