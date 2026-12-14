import TurnPairs

/-! # The moving paired inputs have zero common intersection -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


open Motion
section
variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (P : Submodule ℂ X) (M : P →ₗ[ℂ] X)

def movable (t : ℂ) : P →ₗ[ℂ] X := P.subtype + t • M

def stationary : Submodule ℂ X where
  carrier := {x | ∀ᶠ t in 𝓝[≠] (0 : ℂ), x ∈ LinearMap.range (movable P M t)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact Eventually.of_forall fun _ => Submodule.zero_mem _
  add_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro _ _ a b
    exact (a.and b).mono fun _ p => Submodule.add_mem _ p.1 p.2
  smul_mem' := by
    simp only [Set.mem_ofPred_eq]
    intro c _ a
    exact a.mono fun _ p => Submodule.smul_mem _ c p

theorem stationary_le : stationary P M ≤ P := by
  intro x hx
  by_contra bad
  let D := (Submodule.span ℂ {x}).mkQ
  have inj : Function.Injective (D.comp P.subtype) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b e
    obtain ⟨c,ce⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.Quotient.mk_eq_zero _).mp (show D b.val = 0 from e))
    by_cases nc : c = 0
    · exact Subtype.ext (by rw [← ce,nc,zero_smul]; rfl)
    exact (bad ((P.smul_mem_iff nc).mp (ce.symm ▸ b.property))).elim
  have k : Function.Injective (fun t : ℂ => -t⁻¹) := fun _ _ h => inv_injective (neg_injective h)
  have ev := (k.tendsto_cofinite.eventually
    (keep_injective _ (D.comp M) inj)).filter_mono (nhdsNE_le_cofinite 0)
  have a : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,⟨hit,h⟩,nt⟩ := ((ev.and hx).and a).exists
  obtain ⟨b,f⟩ := h
  change b.val + t • M b = x at f
  have q : D b.val + t • D (M b) = 0 := by
    rw [← map_smul,← map_add,f]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (Set.mem_singleton _))
  have u : b = 0 := by
    apply (injective_iff_map_eq_zero _).mp hit
    change D (M b) - -t⁻¹ • D b.val = 0
    rw [sub_eq_zero,neg_smul,eq_neg_of_add_eq_zero_left q,smul_neg,neg_neg,inv_smul_smul₀ nt]
  subst b
  simp only [Submodule.coe_zero,map_zero,smul_zero,add_zero] at f
  exact bad (f ▸ P.zero_mem)

theorem stationary_stable (x : stationary P M) :
    M ⟨x.val,stationary_le P M x.property⟩ ∈ stationary P M := by
  let b : P := ⟨x.val,stationary_le P M x.property⟩
  have a : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
  change ∀ᶠ t in 𝓝[≠] (0 : ℂ), M b ∈ LinearMap.range (movable P M t)
  filter_upwards [a,show ∀ᶠ t in 𝓝[≠] (0 : ℂ), x.val ∈ LinearMap.range (movable P M t)
      from x.property] with t nt h
  apply ((LinearMap.range (movable P M t)).smul_mem_iff nt).mp
  apply (Submodule.add_mem_iff_right _ h).mp
  exact ⟨b,rfl⟩

theorem stationary_zero (avoid : ∀ (u : P) (c : ℂ), M u = c • u.val → u.val = 0) :
    stationary P M = ⊥ := by
  by_contra bad
  let U := stationary P M
  let L : End ℂ U := (M.comp (Submodule.inclusion (stationary_le P M))).codRestrict U
    (stationary_stable P M)
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr bad
  obtain ⟨c,h⟩ := L.exists_eigenvalue
  obtain ⟨w,hw⟩ := h.exists_hasEigenvector
  exact hw.2 (Subtype.ext (avoid ⟨w.val,stationary_le P M w.property⟩ c
    (congrArg Subtype.val hw.apply_eq_smul)))

end

theorem stays_zero : stationary r.pairSpace r.mate = ⊥ := by
  apply stationary_zero
  intro B c e
  by_contra ne
  have d := r.mate_eq B
  rw [e,map_smul] at d
  exact no_scalar r.correct r.g.detects r.pure.independent _ ne c d.symm

end Rank41.Radial

#print axioms Rank41.Radial.stationary_zero
#print axioms Rank41.Radial.stays_zero
