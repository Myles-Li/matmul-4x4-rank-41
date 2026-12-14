import DoubleThree

/-! # Matched pairs of coefficients have dimension eight -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Chart
variable (d : Chart t)

abbrev pairedRows (t : Twv.Frame r) := t.sliceSpace.prod t.sliceSpace

def firstMatch := pairedRows t ⊓ LinearMap.ker d.testSum

theorem all_base (x : r.pairSpace) (g : System t) : t.base x ∈ t.sliceSpace := by
  have j : t.piece = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
    (by rw [finrank_top,g.dim,← t.dim_piece,g.live,g.loss])
  rw [t.base_mem,j];trivial

theorem sum_full : (pairedRows t).map d.testSum = ⊤ := by
  let P := (pairedRows t).map d.testSum
  have h : ann P = ⊥ := by
    apply bot_unique
    intro a m
    have z : a ∈ ann (LinearMap.range d.rowSum) := by
      apply ann_iff.mpr
      rintro _ ⟨⟨u,v⟩,rfl⟩
      exact ann_iff.mp m _ ⟨(t.base u,t.base v),⟨all_base _ d.toSystem,all_base _ d.toSystem⟩,rfl⟩
    obtain ⟨b,e⟩ := Submodule.mem_span_singleton.mp (d.local_zero z)
    obtain ⟨u,w,k⟩ := d.mix_active (s := e₀) (by simp)
    have n : d.f u ≠ 0 := by simpa [mix] using k
    obtain ⟨v,o,j⟩ := (t.slice_live d.two d.wide).ge w
    have q := ann_iff.mp m _ ⟨(v,0),⟨o,t.sliceSpace.zero_mem⟩,rfl⟩
    change a ⬝ᵥ (signal 40 d.f v + signal 40 d.j 0) = 0 at q
    rw [map_zero,add_zero,← e,smul_dotProduct,signal_dot,j,smul_eq_mul] at q
    rw [Submodule.mem_bot,← e,(mul_eq_zero.mp q).resolve_right n,zero_smul]
  have q := ann_dim P
  rw [h,finrank_bot,add_zero] at q
  exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,dimV];exact q.ge)

theorem first_dim : finrank ℂ d.firstMatch = 8 := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  let _ := finite_part t.sliceSpace
  have b := balance (pairedRows t) d.testSum
  rw [d.sum_full,finrank_top,dimV] at b
  have j : finrank ℂ (pairedRows t) = 12 := by
    rw [pairedRows,(pairEquiv _ _).finrank_eq,finrank_prod,t.dim_slice d.two d.wide,
      ← t.dim_piece,d.live,d.loss]
  rw [j] at b
  exact Nat.add_left_cancel (n := 4) b

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.sum_full
#print axioms Rank41.Ten.Chart.first_dim
