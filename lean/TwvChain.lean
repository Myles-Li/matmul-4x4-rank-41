import TwvWide

/-! # The second lift along a pencil -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial



open Filter Motion

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [Module.Finite ℂ X]
    [AddCommGroup Y] [Module ℂ Y]

theorem persistent_range {f g : X →ₗ[ℂ] Y} {y : Y}
    (p : ∀ᶠ t : ℂ in cofinite, rk (g - t • f) ≤ rk f)
    (h : ∀ t : ℂ, y ∈ LinearMap.range (g - t • f)) : y ∈ LinearMap.range f := by
  by_contra bad
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let T := LinearMap.range f
  let D : T × ℂ →ₗ[ℂ] Y := T.subtype.coprod ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight y)
  let B := (g.comp s).comp (LinearMap.fst ℂ T ℂ)
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,c⟩ e
    change u.val + c • y = 0 at e
    have z : c = 0 := by
      by_contra nc
      apply bad
      exact (T.smul_mem_iff nc).mp ((T.add_mem_iff_right u.property).mp (e.symm ▸ T.zero_mem))
    subst c
    rw [zero_smul,add_zero] at e
    exact Prod.ext (Subtype.ext e) rfl

  obtain ⟨t,a,b⟩ := ((keep_injective D B inj).and p).exists
  have sub : LinearMap.range (B - t • D) ≤ LinearMap.range (g - t • f) := by
    rintro _ ⟨⟨u,c⟩,rfl⟩
    have v := (LinearMap.range (g - t • f)).sub_mem
      (show (g - t • f) (s u) ∈ LinearMap.range (g - t • f) from ⟨s u,rfl⟩)
      ((LinearMap.range (g - t • f)).smul_mem t
        ((LinearMap.range (g - t • f)).smul_mem c (h t)))
    change g (s u) - t • (u.val + c • y) ∈ _
    rw [smul_add,sub_add_eq_sub_sub]
    rw [LinearMap.sub_apply,LinearMap.smul_apply,show f (s u) = u.val from
      congrArg Subtype.val (LinearMap.congr_fun hs u)] at v
    exact v
  have low := (Submodule.finrank_mono sub).trans b
  rw [LinearMap.finrank_range_of_inj a,finrank_prod,finrank_self] at low
  exact Nat.not_succ_le_self _ low

theorem Peak.lift_twice {S : Submodule ℂ (V →ₗ[ℂ] X)} {y : V} (m : Peak S y)
    {T : V →ₗ[ℂ] X} (h : T ∈ S) (z : T y = 0) (b : V) :
    ∃ U ∈ S, U y = T b ∧ ∃ L ∈ S, L y = U b := by
  let A := restrictAt S
  have p : ∀ᶠ t : ℂ in cofinite, rk (A b - t • A y) ≤ rk (A y) := by
    apply Eventually.of_forall
    intro t
    rw [← map_smul,← map_sub]
    have k := m (b - t • y)
    rw [atPoint_eq,atPoint_eq] at k
    exact k
  let X₀ : S := ⟨T,h⟩
  obtain ⟨U,hu⟩ := vary_kernel (A y) (A b) p (x := X₀) z
  have k : A b U ∈ LinearMap.range (A y) := by
    apply persistent_range p
    intro t
    refine ⟨U + t • X₀,?_⟩
    rw [LinearMap.sub_apply,map_add,map_smul,LinearMap.smul_apply,map_add,map_smul,
      show A y X₀ = 0 from z,smul_zero,add_zero,hu,add_sub_cancel_right]
  obtain ⟨L,hl⟩ := k
  exact ⟨_,U.property,hu,_,L.property,hl⟩

end Rank41.Twv

#print axioms Rank41.Twv.Peak.lift_twice
