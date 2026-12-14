import HorizontalPlane

/-! # Avoiding the finitely many exceptional anchor planes -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


open Horizontal Motion Filter Topology

namespace Chart
variable {D : Submodule ℂ V}

theorem direction_normal (k : d.Jump) : ∃ a : V, a ≠ 0 ∧ d.direction = perp a :=
  normal (d.dim_direction.trans k.dim)

theorem on_direction {a : V} (g : d.direction = perp a) {Z : Tensor 40} (p : Z ∈ cut t d.j) :
    Z a = 0 := by
  apply (shape_zero p _).mp
  apply dot_tests
  intro c
  rw [symmetric _ ((t.pool_iff _).mp p.1).1]
  exact show shape 40 d.f Z c ∈ perp a from g.le (d.plane_mem p ⟨c,rfl⟩)

theorem select_plane (d : Chart t) (m : finrank ℂ D = 3)
    {E : Submodule ℂ V} (e : finrank ℂ E ≤ 2) :
    ∃ b, d.Good b ∧ finrank ℂ (Section D b) = 2 ∧
      finrank ℂ (cuts r (Section D b)) ≤ 6 ∧ ¬Section D b ≤ E := by
  obtain ⟨A,N,h,q⟩ := nice_first d.eligible
  let I := {c : ℂ // (entries N - c • entries A).rank ≤ 2}
  let _ : Finite I := (finite_low h.high (entries N)).to_subtype
  let L : Option I → Submodule ℂ V
    | none => E
    | some c => ann (LinearMap.ker (entries N - c.val • entries A).mulVecLin)
  obtain ⟨P,g,l⟩ := avoids m L general_all
  obtain ⟨a,u⟩ := g.1
  have c : ∀ᶠ t in 𝓝[≠] (0 : ℂ), d.Good (r.y - t • a) := by
    simpa only [step,smul_neg,sub_eq_add_neg] using
      (eventually_nhdsWithin_of_eventually_nhds (s := ({0} : Set ℂ)ᶜ) (d.near (-a)))
  obtain ⟨t,k,w⟩ := (c.and ((g.2 _ u r.y).filter_mono (nhdsNE_le_cofinite 0))).exists
  obtain ⟨_,v,j⟩ := l _ w
  refine ⟨_,k,v,?_,fun p => ?_⟩
  · by_contra! x
    obtain ⟨c,y,z⟩ := low_source h q v x
    have r := Submodule.finrank_mono (j (some ⟨c,y⟩) z.le)
    change finrank ℂ D ≤ finrank ℂ (ann (LinearMap.ker _)) at r
    rw [← z,m,v] at r
    contradiction
  have r := (Submodule.finrank_mono (j none p)).trans e
  rw [m] at r
  contradiction

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.select_plane
#print axioms Rank41.Ten.Chart.on_direction
