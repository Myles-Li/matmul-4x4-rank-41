import HorizontalLocal

/-! # A lower bound for the physical image of a horizontal system -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


variable {v : V}

theorem Chosen.large (k : Chosen d v b) (n : v ≠ 0) (l : W ≤ columnsIn (perp v)) (p : Peak W b)
    (j : 2 ≤ finrank ℂ (Here t v b)) (f : ∀ T ∈ Here t v b, Realizes r W T) :
    9 ≤ finrank ℂ W := by
  let _ := tensor_finite (n := 40)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Tensor 40)
  let H := Here t v b
  obtain ⟨U,u,m⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show H ≠ ⊥ by
    intro e;change 2 ≤ finrank ℂ H at j;rw [e,finrank_bot] at j;contradiction)
  let L := Submodule.span ℂ {U}
  have e : ¬ H ≤ L := by
    intro q
    have h := j.trans (Submodule.finrank_mono q)
    rw [show finrank ℂ L = 1 from finrank_span_singleton m] at h
    contradiction
  obtain ⟨T,a,o⟩ := SetLike.not_le_iff_exists.mp e
  obtain ⟨x,h⟩ := ((t.pool_iff _).mp (here_iff.mp a).1).1.2.2
  obtain ⟨y,g⟩ := ((t.pool_iff _).mp (here_iff.mp u).1).1.2.2
  obtain ⟨z,yx⟩ := general_weight x y
  have r : T + z • U ∈ H := H.add_mem a (H.smul_mem _ u)
  have q : T + z • U ∉ L := fun v => o ((L.add_mem_iff_left
    (L.smul_mem z (Submodule.mem_span_singleton.mpr ⟨1,one_smul _ _⟩))).mp v)
  have b := k.word r (fun v => q (v.symm ▸ L.zero_mem)) (h.add (g.smul z))
  apply nine k n l p (b.2 W (f _ r)) ((k.word u m g).2 W (f _ u)) yx b.1
  intro c
  have ne : U + (-c) • (T + z • U) ≠ 0 := by
    intro h
    have s : U = c • (T + z • U) := by rwa [neg_smul,← sub_eq_add_neg,sub_eq_zero] at h
    by_cases nc : c = 0
    · apply m;rw [s,nc,zero_smul]
    exact q ((L.smul_mem_iff nc).mp (Submodule.mem_span_singleton.mpr ⟨1,by
      rw [one_smul];exact s⟩))
  have d := k.word (H.add_mem u (H.smul_mem (-c) r)) ne (g.add ((h.add (g.smul z)).smul (-c)))
  rw [neg_smul,← sub_eq_add_neg] at d
  exact d.1

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.Chosen.large
