import HorizontalExclusion

/-! # Dual words in the reflected radial system -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


theorem dual_word (m : r.Mirror s) (w : Words 40) (L B : Mat4) :
    w ⬝ᵥ send s.F L B = pairing B (Twv.raw r.F (trMat L) w) := by
  rw [Twv.raw,LinearMap.comp_apply,r.pair_out]
  apply Finset.sum_congr rfl
  intro i _
  rw [send_apply,m.left,m.right]
  change w i * (_ * _) = r.F.left i (trMat L) * w i * _
  ring

theorem represented (m : r.Mirror s) {w : Words 40}
    (z : ∀ f ∈ s.S, w ⬝ᵥ f = 0) :
    ∃ B, ∀ i ∉ s.I, w i = r.F.right i B := by
  obtain ⟨g,hg⟩ := (testOut s.F s.I).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (test_surjective _ _ s.fills))
  let d : LabelRead := (dotProductBilin ℂ ℂ w).comp
    (g.comp (LinearMap.inl ℂ Mat4 (↥s.I → ℂ)))
  refine ⟨entries d,fun i e => ?_⟩
  rw [m.reverse.right,pairing_swap,pairing_entries]
  have f : testOut s.F s.I (Pi.single i 1) = (s.F.output i,0) :=
    Prod.ext (s.on_single i).1 (funext (fun j => s.off_single e _ j.property))
  have b : g (s.F.output i,0) - Pi.single i 1 ∈ s.S := by
    rw [show s.S = LinearMap.ker (testOut s.F s.I) from rfl,LinearMap.mem_ker,map_sub,f]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hg _)
  have k := z _ b
  rw [dotProduct_sub,sub_eq_zero] at k
  change w i = w ⬝ᵥ g (s.F.output i,0)
  rw [k]
  simp [dotProduct,Pi.single_apply]

theorem at_outer (t : Twv.Frame r) (u : r.pairSpace) (x a : V)
    (h : OpenSlot r.F r.i r.j (vecMulVec x r.y)) :
    Twv.raw r.F (vecMulVec x r.y) ((t.base u).1 a) =
      vecMulVec a (t.R (vecMulVec x r.y) u) := by
  rw [(t.base_legal u).2.2.2 _ h,t.base_decode,t.core_y,
    pulse_zero (s := t.base u) (c := r.y) (by rw [pulse_base,t.read_y,map_zero]),add_zero]

end Rank41.Nine

#print axioms Rank41.Nine.dual_word
#print axioms Rank41.Nine.represented
#print axioms Rank41.Nine.at_outer
