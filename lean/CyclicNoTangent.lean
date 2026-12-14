import CyclicDelta

/-! # Exclusion of a common first-order variation -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}

variable {r : Radial 40} {m : Model X y} {v : V}

namespace Rows
variable (w : Rows r m)

theorem extra_count (q : ¬ w.image ≤ single (m := m) v)
    {x : Dual ℂ X} (e : m.dual.action.Eigen v x) (n : x ≠ 0) :
    11 ≤ finrank ℂ w.image + finrank ℂ (w.missing x) := by
  have l : w.excess x ≠ ⊥ := by
    intro k
    apply q
    intro g h
    apply single_iff.mpr
    intro i
    have d := w.delta_excess e i h
    rwa [k,Submodule.mem_bot] at d
  rw [w.count e n]
  exact Nat.add_le_add_left (positive_sub l) 10

theorem small_fiber (q : ¬ w.image ≤ single (m := m) v)
    (p : w.fiber v ≠ ⊥) (d : finrank ℂ w.image ≤ finrank ℂ (w.fiber v) + 1) :
    finrank ℂ (w.fiber v) ≤ 1 := by
  obtain ⟨x,e,n⟩ := w.weight_present p
  apply w.bound e n
  have z := w.extra_count q e n
  omega

theorem pure_of_tangent (b : Root m v) (p : b.h ∈ w.image)
    (t : ∀ g ∈ w.image, b.Tangent g) : w.image ≤ single (m := m) v := by
  by_contra q
  have k : w.image ⊓ LinearMap.ker b.direction = w.fiber v := by
    ext g
    exact ⟨fun h => ⟨h.1,(b.ker_direction (t g h.1)).mp h.2⟩,
      fun h => ⟨h.1,(b.ker_direction (t g h.1)).mpr h.2⟩⟩
  have a := balance w.image b.direction
  rw [k] at a
  have l := b.room w p t
  have j := w.extra_count q b.eigen b.nz
  have r : finrank ℂ (w.fiber v) ≤ 4 := by
    rw [← w.output_dim]
    exact (Submodule.finrank_le _).trans dimV.le
  have f : w.fiber v ≠ ⊥ := by
    intro e
    have m0 : b.h ∈ w.fiber v := ⟨p,b.pure⟩
    rw [e,Submodule.mem_bot] at m0
    exact b.nonzero (by rw [m0];rfl)
  have s := w.small_fiber q f (by omega)
  have c := Submodule.finrank_lt_finrank_of_lt (show w.fiber v < w.image from
    lt_of_le_not_ge inf_le_left (fun e => q (e.trans inf_le_right)))
  omega

end Rows

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Rows.pure_of_tangent
