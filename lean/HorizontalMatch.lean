import HorizontalFour

/-! # Every tensor on the horizontal three-space has a match -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


open Horizontal

structure Drop (d : Chart t) (v : V) : Prop where
  jump : d.Jump
  nz : v ≠ 0
  image : t.sliceSpace.map (signal 40 d.j) = perp v

theorem normal {D : Submodule ℂ V} (h : finrank ℂ D = 3) : ∃ v : V, v ≠ 0 ∧ D = perp v := by
  have a := ann_dim D
  obtain ⟨v,l,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show ann D ≠ ⊥ by
    intro e;rw [e,finrank_bot] at a;omega)
  exact ⟨v,n,Submodule.eq_of_le_of_finrank_le (fun _ k => ann_iff.mp l _ k)
    ((perp_dim n).le.trans h.ge)⟩

theorem Chart.Jump.select (p : d.Jump) : ∃ v, Drop d v := by
  obtain ⟨v,m,e⟩ := normal (D := t.sliceSpace.map (signal 40 d.j)) p
  exact ⟨v,p,m,e⟩

namespace Drop
variable {v : V} (g : Drop d v)
include g

theorem silent {s : Datum 40} (m : s ∈ t.sliceSpace) : v ⬝ᵥ signal 40 d.j s = 0 :=
  show signal 40 d.j s ∈ perp v from g.image.le ⟨s,m,rfl⟩

theorem left {T : Tensor 40} (h : T ∈ t.pool) (z : T v = 0) :
    ∃ U, (T,U) ∈ d.secondMatch := by
  let A := symmetricForms ⊓ LinearMap.ker (LinearMap.applyₗ v)
  have e : A ≤ t.pool.map (shape 40 d.j) := by
    have k : t.pool.map (shape 40 d.j) ≤ A := by
      rintro _ ⟨Z,l,rfl⟩
      have p := (t.pool_iff _).mp l
      refine ⟨symmetric _ p.1,LinearMap.mem_ker.mpr (dot_tests fun u => ?_)⟩
      change u ⬝ᵥ shape 40 d.j Z v = 0
      rw [symmetric _ p.1]
      exact g.silent (p.2 _)
    have a : finrank ℂ A ≤ 6 := symmetric_dim A (perp v) (fun _ p => p.1)
      (fun C p c => show v ⬝ᵥ C c = 0 by
        rw [show v ⬝ᵥ C c = c ⬝ᵥ C v from p.1 v c,show C v = 0 from p.2,dotProduct_zero])
      3 (perp_dim g.nz).le
    exact (Submodule.eq_of_le_of_finrank_le k (a.trans g.jump.count.2.ge)).ge
  have m : shape 40 d.f T ∈ A := ⟨symmetric _ ((t.pool_iff _).mp h).1,by
    change shape 40 d.f T v = 0
    rw [shape_eq,z,map_zero]⟩
  obtain ⟨U,u,q⟩ := e (A.neg_mem m)
  refine ⟨U,d.second_iff.mpr ⟨h,u,fun a => ?_⟩⟩
  change shape 40 d.f T a + shape 40 d.j U a = 0
  rw [q,LinearMap.neg_apply,add_neg_cancel]

end Drop

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Jump.select
#print axioms Rank41.Ten.Drop.left
