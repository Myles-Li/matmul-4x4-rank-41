import ExtnOrigin

/-! # Openness of an exclusion for projective families -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence

open Radial Motion Pencil Filter Topology
variable {n : ℕ} {r : Radial n} {b : V}


section
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

theorem rank_closed (A : X →ₗ[ℂ] Y →ₗ[ℂ] Z) (d : ℕ) :
    IsClosed {x | rk (A x) ≤ d} := by
  let E := Fin (finrank ℂ Z) → ℂ
  let e : Z ≃ₗ[ℂ] E := (Module.finBasis ℂ Z).equivFun
  let L : (Y →ₗ[ℂ] Z) →ₗ[ℂ] Y →ₗ[ℂ] E := LinearMap.compRight ℂ e.toLinearMap
  let B := LinearMap.toContinuousLinearMap.toLinearMap.comp
    (L.comp A)
  have h := isOpen_setOfPred_nat_le_rank (𝕜 := ℂ) (E := Y) (F := E) (d+1)
  rw [← isOpen_compl_iff]
  convert h.preimage B.continuous_of_finiteDimensional using 1
  ext x
  change ¬ rk (A x) ≤ d ↔ ↑(d+1) ≤ Module.rank ℂ (LinearMap.range (e.toLinearMap.comp (A x)))
  rw [← finrank_eq_rank,LinearMap.range_comp,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj (show Function.Injective
      (e.toLinearMap.domRestrict (LinearMap.range (A x))) from
        fun _ _ t => Subtype.ext (e.injective t)),not_le,rk]
  exact_mod_cast Iff.rfl

theorem avoid_near (H : ℂ → X → Prop)
    (closed : IsClosed {p : ℂ × X | H p.1 p.2})
    (scale : ∀ t x (c : ℂ), H t x → H t (c • x))
    (zero : ∀ x, H 0 x → x = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x, H t x → x = 0 := by
  let _ := FiniteDimensional.proper ℂ X
  have h : ({0} : Set ℂ) ×ˢ Metric.sphere (0:X) 1 ⊆ {p : ℂ × X | H p.1 p.2}ᶜ := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩ p
    have e := zero x (by rwa [show (0:ℂ) = t from (Set.mem_singleton_iff.mp ht).symm])
    simp [e] at hx
  obtain ⟨U,V,g,_,i,j,k⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) closed.isOpen_compl h
  filter_upwards [g.mem_nhds (i rfl)] with t ht
  intro x hx
  by_contra n
  have m : ((‖x‖ : ℂ)⁻¹ • x) ∈ Metric.sphere (0:X) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr n)]
  exact k (show (t,_) ∈ U ×ˢ V from ⟨ht,j m⟩) (scale _ _ _ hx)
end

end Rank41.Extn

#print axioms Rank41.Extn.rank_closed
#print axioms Rank41.Extn.avoid_near
