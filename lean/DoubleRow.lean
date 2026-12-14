import DoubleWidth

/-! # The local and global spaces of paired coefficients -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Chart
variable (d : Chart t)

def testSum := (signal 40 d.f).coprod (signal 40 d.j)
def rowSum := d.testSum.comp (t.base.prodMap t.base)

theorem row_at (a : V) (u v : r.pairSpace) :
    a ⬝ᵥ d.rowSum (u,v) = d.f (t.res (t.A a u)) + d.j (t.res (t.A a v)) := by
  change a ⬝ᵥ (signal 40 d.f (t.base u) + signal 40 d.j (t.base v)) = _
  rw [dotProduct_add,signal_dot,signal_dot,pulse_base,pulse_base]

theorem local_zero {a : V} (h : a ∈ ann (LinearMap.range d.rowSum)) : a ∈ ray r.y := by
  apply d.test_zero
  intro u
  have p : t.A a u ∈ t.piece := by
    have j : t.piece = ⊤ := Submodule.eq_of_le_of_finrank_le le_top
      (by rw [finrank_top,d.dim,← t.dim_piece,d.live,d.loss])
    rw [j];trivial
  apply d.joint _ p
  · have e := ann_iff.mp h _ ⟨(u,0),rfl⟩
    rwa [d.row_at,map_zero,map_zero,map_zero,add_zero] at e
  have e := ann_iff.mp h _ ⟨(0,u),rfl⟩
  rwa [d.row_at,map_zero,map_zero,map_zero,zero_add] at e

def one := LinearMap.ker d.rowSum

theorem one_le : finrank ℂ d.one ≤ 5 := by
  have s : ann (LinearMap.range d.rowSum) ≤ ray r.y := fun _ h => d.local_zero h
  have l := Submodule.finrank_mono s
  rw [ray,finrank_span_singleton r.g.toFrame.right_ne] at l
  have a := ann_dim (LinearMap.range d.rowSum)
  have b := d.rowSum.finrank_range_add_finrank_ker
  rw [finrank_prod,d.dim] at b
  unfold one
  omega

theorem one_iff {u v : r.pairSpace} :
    (u,v) ∈ d.one ↔ ∀ a, d.f (t.res (t.A a u)) + d.j (t.res (t.A a v)) = 0 := by
  change d.rowSum (u,v) = 0 ↔ _
  simp_rw [← d.row_at]
  exact ⟨fun h a => by rw [h,dotProduct_zero],dot_tests⟩

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.one_le
#print axioms Rank41.Ten.Chart.one_iff
