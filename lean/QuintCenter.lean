import QuintOthers

/-! # The two column directions of the distinguished group -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv

namespace Parallel
variable {μ : ℂ} {v : V} (a : Parallel r s μ v)
include a


theorem full_rows {X : Submodule ℂ V} (j : X ≤ ann r.W)
    (u : r.nodes μ ≤ rowsIn X) : X = ann r.W := by
  by_contra bad
  have l := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne j bad)
  rw [a.plane] at l
  obtain ⟨C,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show r.nodes μ ≠ ⊥ by
      have k := a.double
      intro q
      rw [q,finrank_bot] at k
      contradiction)
  obtain ⟨y,ny⟩ : ∃ y : V, vecMul y C ≠ 0 := by
    by_contra! e
    exact n (Matrix.vecMul_injective (funext fun w => (e w).trans (vecMul_zero w).symm))
  have h := Seven.line_comparison (Nat.le_of_lt_succ l) (u m y) ny (in_ray _)
  obtain ⟨d,k⟩ := normalized_dot ny
  have p : r.nodes μ ≤ Column.rowLine (vecMul y C) := by
    intro M g
    refine ⟨M *ᵥ d,?_⟩
    apply Matrix.vecMul_injective
    funext z
    change vecMul z (vecMulVec (M *ᵥ d) (vecMul y C)) = vecMul z M
    obtain ⟨c,q⟩ := Submodule.mem_span_singleton.mp (h (u g z))
    rw [vecMul_vecMulVec,dotProduct_mulVec,← q,smul_dotProduct,k,smul_eq_mul,mul_one]
  have z := a.line_node ny p
  rw [a.double] at z
  contradiction

theorem columns : finrank ℂ (shadow r.F (r.groupAt μ)) = 2 := by
  let D := ann (shadow r.F (r.groupAt μ))
  have i : r.nodes μ ≤ columnsIn D := by
    intro C h z
    exact ann_iff.mpr fun x b => by
      rw [dotProduct_comm,dotProduct_mulVec,show vecMul x C = 0 from b C h,zero_dotProduct]
  have k := (r.moving_node a.chosen.smooth a.broad μ).big r.correct
  have g := ann_dim (shadow r.F (r.groupAt μ))
  change _ + finrank ℂ D = 4 at g
  by_contra t
  have d : finrank ℂ D ≤ 1 := by omega
  obtain ⟨h,p,m,n⟩ := a.extra
  let L := (atCol h).domRestrict (r.nodes μ)
  have j : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro C e
    apply Subtype.ext
    apply a.separate C.property
    obtain ⟨z,l⟩ := normalized_dot a.nv
    suffices w : restrictY v C.val = 0 by
      rw [recover_outer l w]
      exact Column.rowLine_mem _ _
    have full : r.W ⊔ ray h = r.H := by
      have x : r.W < r.W ⊔ ray h := lt_of_le_of_ne le_sup_left
        (fun y => n (y.ge (Submodule.mem_sup_right (in_ray h))))
      have q := Submodule.finrank_lt_finrank_of_lt x
      rw [a.counts.1] at q
      apply Submodule.eq_of_le_of_finrank_le (sup_le a.sub
        ((Submodule.span_singleton_le_iff_mem _ _).mpr ((r.H_mem _).mpr ⟨_,m⟩)))
      rw [a.three]
      exact q
    have sub : perp v ≤ LinearMap.ker C.val.mulVecLin := by
      rw [← a.hyper,← full]
      exact sup_le (fun _ x => (a.rows (r.node_first C.property) x).1)
        ((Submodule.span_singleton_le_iff_mem _ _).mpr e)
    exact LinearMap.ext fun u => sub u.property
  have l : LinearMap.range L ≤ D := by
    rintro _ ⟨C,rfl⟩
    exact i C.property h
  have b := (Submodule.finrank_mono l).trans d
  rw [LinearMap.finrank_range_of_inj j,a.double] at b
  contradiction

theorem at_most : (r.cohort μ).card ≤ 8 := by
  have c := (r.moving_node a.chosen.smooth a.broad μ).few r.correct (by decide) a.columns
  rw [cohort,Finset.card_sdiff_of_subset (r.includes_anchors μ),a.chosen.two]
  omega

end Parallel

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Parallel.full_rows
#print axioms Rank41.Radial.Quint.Parallel.columns
#print axioms Rank41.Radial.Quint.Parallel.at_most
