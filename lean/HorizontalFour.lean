import HorizontalJump

/-! # Four tensors at the exceptional projection -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Chart

theorem slice_core (d : Chart t) :
    finrank ℂ (cut t d.j ⊓ LinearMap.ker (LinearMap.applyₗ r.y) :
      Submodule ℂ (Tensor 40)) ≤ 1 := by
  let U := inner t (inner t (LinearMap.ker (d.j.comp t.res)))
  have s : cut t d.j ⊓ LinearMap.ker (LinearMap.applyₗ r.y) ≤ U.map (fieldMap t) := by
    rintro T ⟨a,h⟩
    obtain ⟨u,rfl⟩ := t.exact_field d.two ((t.pool_iff _).mp a.1).1 h
    refine ⟨u,inner_iff.mpr fun b => inner_iff.mpr fun c => ?_,rfl⟩
    have q := LinearMap.mem_ker.mp (cut_at a b).2
    change d.j (t.res (t.A c (t.A b u))) = 0
    rw [← pulse_base,← signal_dot,← t.field_eq,q,dotProduct_zero]
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := r.pairSpace)
  exact (Submodule.finrank_mono s).trans ((Submodule.finrank_map_le _ _).trans
    (d.twice_bound d.j_live))

theorem Jump.count (g : d.Jump) : finrank ℂ (cut t d.j) = 4 ∧
    finrank ℂ (t.pool.map (shape 40 d.j)) = 6 := by
  let _ := tensor_finite (n := 40)
  let _ := finite_part (muted t d.j)
  let _ := finite_part (cut t d.j)
  have l : (cut t d.j).map (LinearMap.applyₗ r.y) ≤ muted t d.j := by
    rintro _ ⟨T,k,rfl⟩
    exact cut_at k _
  have e := (Submodule.finrank_mono l).trans g.dim.le
  have q := Twv.balance (cut t d.j) (LinearMap.applyₗ r.y)
  have u : finrank ℂ (t.pool.map (shape 40 d.j)) ≤ 6 :=
    t.bound_shape d.j 3 (show finrank ℂ (t.sliceSpace.map (signal 40 d.j)) = 3 from g).le
  have a := Twv.balance t.pool (shape 40 d.j)
  rw [d.size] at a
  change finrank ℂ (t.pool.map (shape 40 d.j)) + finrank ℂ (cut t d.j) = 10 at a
  have h := d.slice_core
  omega

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Jump.count
