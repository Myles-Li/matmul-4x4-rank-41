import CyclicFirst

/-! # Purity of first-order variations -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}

variable {r : Radial 40} {m : Model X y} {v : V}

namespace Rows
variable (w : Rows r m)

theorem First.one_line (t : w.First v)
    (q : ¬ w.image ≤ single (m := m) v) {g : (Target X)} (a : g ∈ w.image)
    {i : Fin 4} (n : m.delta v i g ≠ 0) :
    ∀ k, w.image.map (m.delta v k) ≤ w.image.map (m.delta v i) := by
  have d : m.delta v i g ∈ w.image.map (m.delta v i) := ⟨_,a,rfl⟩
  have h := (t.in_fiber w i) d
  by_cases z : w.image ⊓ LinearMap.ker (m.delta v i) ≤ single (m := m) v
  · have l : w.image ⊓ LinearMap.ker (m.delta v i) ≤ w.fiber v := le_inf inf_le_left z
    have r : w.fiber v ≠ ⊥ := by
      intro e
      rw [e,Submodule.mem_bot] at h
      exact n h
    have p := w.small_fiber q r (by
      have u := balance w.image (m.delta v i)
      have b := Submodule.finrank_mono l
      have c := t.small w i
      omega)
    exact fun k => (t.in_fiber w k).trans (line_comparison p h n d)
  obtain ⟨x,⟨m0,y0⟩,u⟩ := SetLike.not_le_iff_exists.mp z
  obtain ⟨j,hj⟩ := not_forall.mp (mt single_iff.mpr u)
  exact common_image (t.small w) (t.pair w) a n m0 (LinearMap.mem_ker.mp y0) hj

theorem First.pure (t : w.First v) : w.image ≤ single (m := m) v := by
  by_contra q
  obtain ⟨g,a,u⟩ := SetLike.not_le_iff_exists.mp q
  obtain ⟨i,n⟩ := not_forall.mp (mt single_iff.mpr u)
  have d : m.delta v i g ∈ w.image.map (m.delta v i) := ⟨_,a,rfl⟩
  have h := (t.in_fiber w i) d
  have z : m.delta v i g m.z ≠ 0 := fun e => n (single_zero h.2 e)
  obtain ⟨c,k⟩ := normalized_dot z
  let b : Root m v := ⟨_,h.2,c,by rw [dotProduct_comm];exact k⟩
  have p : w.image.map (m.delta v i) ≤ Submodule.span ℂ {b.h} :=
    line_comparison (t.small w i) d n (Submodule.subset_span (Set.mem_singleton b.h))
  apply q
  apply w.pure_of_tangent b h.1
  intro x l j
  obtain ⟨s,e⟩ := Submodule.mem_span_singleton.mp (p (t.one_line w q a n j ⟨_,l,rfl⟩))
  exact ⟨s,e.symm⟩

end Rows

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Rows.First.pure
