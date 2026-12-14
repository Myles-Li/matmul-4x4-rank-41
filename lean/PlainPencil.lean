import LastFourChart

/-! # A two-parameter pencil of injective maps -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}


variable {E U : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

namespace Pencil2
variable (C : E →ₗ[ℂ] U →ₗ[ℂ] V)

structure Pair (C : E →ₗ[ℂ] U →ₗ[ℂ] V) : Prop where
  two : finrank ℂ E = 2
  three : finrank ℂ U = 3
  inj : ∀ e : E, e ≠ 0 → Function.Injective (C e)

variable {C}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ U] in
theorem Pair.swap (a : Pair C) {x : U} (n : x ≠ 0) : Function.Injective (C.flip x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro e h
  by_contra p
  exact n ((a.inj e p) (h.trans (map_zero _).symm))

omit [FiniteDimensional ℂ U] in
theorem Pair.find (a : Pair C) : ∃ e f : E, e ≠ 0 ∧ ∀ c : ℂ, f ≠ c • e := by
  let : Nontrivial E := finrank_pos_iff.mp (show 0 < finrank ℂ E by rw [a.two];decide)
  obtain ⟨e,ne⟩ := exists_ne (0 : E)
  have d : Submodule.span ℂ {e} ≠ ⊤ := by
    intro l
    have v := finrank_span_singleton (K := ℂ) ne
    rw [l,finrank_top,a.two] at v
    contradiction
  obtain ⟨f,h⟩ : ∃ f : E, f ∉ Submodule.span ℂ {e} := by
    by_contra! j
    exact d (top_unique fun x _ => j x)
  exact ⟨e,f,ne,fun c k => h (Submodule.mem_span_singleton.mpr ⟨c,k.symm⟩)⟩

theorem Pair.spans (a : Pair C) {D : Submodule ℂ V}
    (h : ∀ e x, C e x ∈ D) : D = ⊤ := by
  by_contra k
  have d := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr k)
  rw [finrank_top,dimV] at d
  obtain ⟨e,f,n,s⟩ := a.find
  let : AddCommGroup D := Module.addCommMonoidToAddCommGroup ℂ
  rcases singular_member ((C e).codRestrict D (h e)) ((C f).codRestrict D (h f))
    (by rw [a.three];decide) (by rw [a.three];exact Nat.le_of_lt_succ d)
    with ⟨x,nx,l⟩ | ⟨c,x,nx,l⟩
  · exact nx (a.inj e n ((show C e x = 0 from congrArg Subtype.val l).trans (map_zero _).symm))
  exact s c (a.swap nx (show C f x = (C.flip x) (c • e) by
    rw [map_smul];exact congrArg Subtype.val l))

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.Pair.spans
