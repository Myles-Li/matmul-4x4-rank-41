import CohortPlaneView

/-! # Common output directions from the intersection of two kernels -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} 
open CoefficientRankSum RectangularCompletion
open scoped Classical


variable {F : Square ℂ (Fin 40)} {s : Finset (Fin 40)} {D E U : Submodule ℂ V}
  {z : V}

def shared (F : Square ℂ (Fin 40)) (s : Finset (Fin 40)) (D E : Submodule ℂ V) :=
  quiet F s D ⊓ quiet F s E

theorem shared_kills {M : Mat4} (a : M ∈ shared F s D E) : D ⊔ E ≤ LinearMap.ker M.mulVecLin :=
  sup_le (fun _ j => vanishOn_iff.mp a.1.2 _ j) (fun _ j => vanishOn_iff.mp a.2.2 _ j)

theorem shared_dim (l : finrank ℂ (D ⊔ E : Submodule ℂ V) = 3) :
    finrank ℂ (shared F s D E) ≤ finrank ℂ (carrier (shared F s D E)) := by
  let H := D ⊔ E
  let W := shared F s D E
  obtain ⟨v,_,k⟩ := SetLike.not_le_iff_exists.mp (show ¬ ⊤ ≤ H by
    intro a; change finrank ℂ H = 3 at l;rw [top_unique a,finrank_top,dimV] at l;contradiction)
  have e : H ⊔ ray v = ⊤ := by
    have q : H < H ⊔ ray v := lt_of_le_not_ge le_sup_left (fun a =>
      k ((sup_le_iff.mp a).2 (Submodule.mem_span_singleton_self _)))
    have u := Submodule.finrank_lt_finrank_of_lt q
    change finrank ℂ H = 3 at l
    rw [l] at u
    exact Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top,dimV];exact u)
  have b : W ⊓ LinearMap.ker (atCol v) = ⊥ := by
    apply bot_unique
    intro M p
    have j : H ⊔ ray v ≤ LinearMap.ker M.mulVecLin :=
      sup_le (shared_kills p.1) ((Submodule.span_singleton_le_iff_mem _ _).mpr p.2)
    exact Matrix.mulVec_injective (funext fun x =>
      (show M *ᵥ x = 0 from j (e.ge Submodule.mem_top)).trans (zero_mulVec x).symm)
  have t := Twv.balance W (atCol v)
  rw [b,finrank_bot,add_zero] at t
  exact t.ge.trans (Submodule.finrank_mono (show W.map (atCol v) ≤ carrier W by
    rintro _ ⟨M,p,rfl⟩
    exact all_columns W p v))

theorem shared_le (a : z ∈ D) (q : D ⊔ E ⊔ U = ⊤) :
    carrier (shared F s D E) ≤ imageOn (remainingAt F s z) U := by
  apply Submodule.span_le.mpr
  rintro _ ⟨M,k,x,rfl⟩
  obtain ⟨v,p,w,l,rfl⟩ := Submodule.mem_sup.mp (q.ge (show x ∈ ⊤ from Submodule.mem_top))
  rw [mulVec_add,show M *ᵥ v = 0 from shared_kills k p,zero_add]
  exact image_mem (quiet_le _ _ a k.1) l

end Rank41.Ten

#print axioms Rank41.Ten.shared_dim
#print axioms Rank41.Ten.shared_le
