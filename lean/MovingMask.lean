import BlankTests

/-! # Sizes of fixed masks with a moving null direction -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


open Pencil Radial
open scoped Classical

variable {n : ℕ} {G : Square ℂ (Fin n)} {s : Finset (Fin n)} {y u : V}

structure Moving (G : Square ℂ (Fin n)) (s : Finset (Fin n)) (u y : V) : Prop where
  right : y ≠ 0
  smooth : Smooth G y
  zero : Blank G s (vecMulVec u y)
  exposed : ∃ w, maskRows G (↑s : Set (Fin n)) w u ≠ 0

theorem Moving.big (t : Moving G s u y) (h : Correct G) : 2 ≤ finrank ℂ (shadow G s) := by
  obtain ⟨w,nw⟩ := t.exposed
  have nu : u ≠ 0 := fun e => nw (by rw [e,map_zero])
  have k : u ∈ shadow G s := blank_shadow h t.zero t.right
  have l : ray u ≤ shadow G s := (Submodule.span_singleton_le_iff_mem _ _).mpr k
  apply le_trans (show 2 ≤ finrank ℂ (ray u) + 1 by rw [show finrank ℂ (ray u) = 1 from
    finrank_span_singleton nu])
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_of_ne l
  intro e
  obtain ⟨d,b⟩ := shadow_motion h t.right t.smooth t.zero w
  obtain ⟨a,c⟩ := Submodule.mem_span_singleton.mp (e.ge d.property)
  apply nw
  rw [← b,LinearMap.domRestrict_apply,← c,map_smul,(mask_zero _ _ _ _).mpr t.zero,smul_zero]

set_option maxHeartbeats 600000 in
theorem Moving.thin (t : Moving G s u y) (h : Correct G) (a : finrank ℂ (shadow G s) = 2) :
    rk (visible (reflect G).transpose (shadow G s) s) ≤ 1 := by
  obtain ⟨w,nw⟩ := t.exposed
  have nu : u ≠ 0 := fun e => nw (by rw [e,map_zero])
  obtain ⟨D,d,m⟩ := line_pencil (maskRows G (↑s : Set (Fin n))) a t.right nu
    ((mask_zero _ _ _ _).mpr t.zero) (t.smooth _) (fun w nw _ z =>
      blank_shadow h ((mask_zero _ _ _ _).mp z) nw) (shadow_motion h t.right t.smooth t.zero) t.exposed
  let L : Mat4 →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun i =>
    if i ∈ s then G.left i else 0
  have k {Z : Mat4} (z : Z ∈ columnsIn (shadow G s)) : L Z ∈ D := by
    have eq : Z = ∑ i : Fin 4, vecMulVec (Z *ᵥ Pi.single i 1) (Pi.single i 1) := by
      ext i j
      simp [Matrix.sum_apply,vecMulVec_apply,Pi.single_apply]
    rw [eq,map_sum]
    refine D.sum_mem fun i _ => ?_
    have b : L (vecMulVec (Z *ᵥ Pi.single i 1) (Pi.single i 1)) =
        maskRows G (↑s : Set (Fin n)) (Pi.single i 1) (Z *ᵥ Pi.single i 1) := by
      funext j
      by_cases b : j ∈ s <;> simp [L,maskRows,b]
    rw [b]
    exact m _ _ (z _)
  have k' : LinearMap.range (L.domRestrict (columnsIn (shadow G s))) ≤ D := by
    rintro _ ⟨Z,rfl⟩
    exact k Z.property
  refine le_trans (rk_mono ?_) ((Submodule.finrank_mono k').trans d)
  intro Z e
  funext i
  change G.left i Z.val.transpose.transpose = 0
  rw [transpose_transpose]
  simpa [L,i.property] using congrFun e i

end Rank41.Restriction

#print axioms Rank41.Restriction.Moving.big
#print axioms Rank41.Restriction.Moving.thin
