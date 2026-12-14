import HorizontalMatch

/-! # Two local tensors on every horizontal section -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

open Horizontal
namespace Drop
variable {v b : V} (g : Drop d v)
include g


theorem seven :
    7 ≤ finrank ℂ (t.pool ⊓ LinearMap.ker (LinearMap.applyₗ v) : Submodule ℂ (Tensor 40)) := by
  let _ := tensor_finite (n := 40)
  let _ := finite_part (muted t d.j)
  have l : t.pool.map (LinearMap.applyₗ v) ≤ muted t d.j := by
    rintro _ ⟨T,k,rfl⟩
    have p := (t.pool_iff _).mp k
    refine ⟨p.2 _,LinearMap.mem_ker.mpr (dot_tests fun c => ?_)⟩
    change c ⬝ᵥ shape 40 d.j T v = 0
    rw [symmetric _ p.1]
    exact g.silent (p.2 _)
  have a := (Submodule.finrank_mono l).trans g.jump.dim.le
  have z := Twv.balance t.pool (LinearMap.applyₗ v)
  rw [d.size] at z
  omega

theorem pair (b : V) : 2 ≤ finrank ℂ (Here t v b) := by
  let _ := tensor_finite (n := 40)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  let _ := finite_part t.sliceSpace
  let C := (t.pool ⊓ LinearMap.ker (LinearMap.applyₗ v) : Submodule ℂ (Tensor 40))
  let S := C.map (LinearMap.applyₗ b)
  have h (s) (k : s ∈ S) : s ∈ t.sliceSpace ∧ v ⬝ᵥ signal 40 d.f s = 0 := by
    obtain ⟨T,m,rfl⟩ := k
    have p := (t.pool_iff _).mp m.1
    refine ⟨p.2 _,?_⟩
    change v ⬝ᵥ shape 40 d.f T b = 0
    rw [symmetric _ p.1,shape_eq,show T v = 0 from m.2,map_zero,dotProduct_zero]
  have e : S < t.sliceSpace := by
    refine lt_of_le_not_ge (fun _ a => (h _ a).1) ?_
    intro l
    obtain ⟨x,w⟩ := normalized_dot g.nz
    obtain ⟨⟨u,s⟩,m,rfl⟩ := d.sum_full.ge (show x ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)
    change v ⬝ᵥ (signal 40 d.f u + signal 40 d.j s) = 1 at w
    rw [dotProduct_add,(h _ (l m.1)).2,g.silent m.2,zero_add] at w
    exact zero_ne_one w
  have q := Submodule.finrank_lt_finrank_of_lt e
  rw [d.six_slices] at q
  exact (show ∀ i j k : ℕ, i+j=k → 7≤k → i<6 → 2≤j by intros;omega) _ _ _
    (Twv.balance C (LinearMap.applyₗ b)) g.seven q

end Drop
end Rank41.Ten

#print axioms Rank41.Ten.Drop.seven
#print axioms Rank41.Ten.Drop.pair
