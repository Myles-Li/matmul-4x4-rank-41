import RankControl

/-! # First variations of a family of linear maps -/

noncomputable section
namespace Rank41.Motion
open Module Matrix Rank41.Incidence


open Filter

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y]

theorem keep_injective (f g : X →ₗ[ℂ] Y) (inj : Function.Injective f) :
    ∀ᶠ t : ℂ in cofinite, Function.Injective (g - t • f) := by
  obtain ⟨p,hp⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let H : End ℂ X := p.comp g
  rw [eventually_cofinite]
  refine H.finite_hasEigenvalue.subset ?_
  intro t ht
  change ¬ Function.Injective (g - t • f) at ht
  rw [injective_iff_map_eq_zero] at ht
  push Not at ht
  obtain ⟨x,hx,nx⟩ := ht
  apply End.hasEigenvalue_of_hasEigenvector (x := x)
  refine ⟨End.mem_eigenspace_iff.mpr ?_,nx⟩
  have e : g x = t • f x := sub_eq_zero.mp hx
  change p (g x) = _
  rw [e,map_smul,show p (f x) = x from LinearMap.congr_fun hp x]

theorem keep_rank (f g : X →ₗ[ℂ] Y) : ∀ᶠ t : ℂ in cofinite, rk f ≤ rk (g - t • f) := by
  obtain ⟨s,p⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  filter_upwards [keep_injective (LinearMap.range f).subtype (g.comp s)
    (Submodule.subtype_injective _)] with t ht
  have eq : g.comp s - t • (LinearMap.range f).subtype = (g - t • f).comp s := by
    apply LinearMap.ext
    intro y
    change g (s y) - t • y.val = g (s y) - t • f (s y)
    rw [show f (s y) = y.val from congrArg Subtype.val (LinearMap.congr_fun p y)]
  rw [eq] at ht
  have u := Submodule.finrank_mono (LinearMap.range_comp_le_range s (g - t • f))
  rwa [LinearMap.finrank_range_of_inj ht] at u

theorem vary_kernel (f g : X →ₗ[ℂ] Y) (p : ∀ᶠ t : ℂ in cofinite, rk (g - t • f) ≤ rk f)
    {x : X} (fx : f x = 0) : g x ∈ LinearMap.range f := by
  by_contra bad
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let T := LinearMap.range f
  let D : T × ℂ →ₗ[ℂ] Y := T.subtype.coprod ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (g x))
  let B : T × ℂ →ₗ[ℂ] Y := (g.comp s).comp (LinearMap.fst ℂ T ℂ)
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    rintro ⟨u,c⟩ h
    change u.val + c • g x = 0 at h
    have z : c = 0 := by
      by_contra n
      apply bad
      have m := (T.add_mem_iff_right u.property).mp (h.symm ▸ T.zero_mem)
      exact (T.smul_mem_iff n).mp m
    subst c
    rw [zero_smul,add_zero] at h
    exact Prod.ext (Subtype.ext h) rfl
  obtain ⟨t,a,b⟩ := ((keep_injective D B inj).and p).exists
  have sub : LinearMap.range (B - t • D) ≤ LinearMap.range (g - t • f) := by
    rintro _ ⟨⟨y,c⟩,rfl⟩
    refine ⟨s y - t • c • x,?_⟩
    change g _ - t • f _ = g (s y) - t • (y.val + c • g x)
    rw [map_sub,map_sub,map_smul,map_smul,map_smul,map_smul,fx,smul_zero,smul_zero,
      sub_zero,show f (s y) = y.val from congrArg Subtype.val (LinearMap.congr_fun hs y),
      smul_add]
    abel
  have h := (Submodule.finrank_mono sub).trans b
  rw [LinearMap.finrank_range_of_inj a,finrank_prod,finrank_self] at h
  exact Nat.not_succ_le_self _ h

end Rank41.Motion

#print axioms Rank41.Motion.keep_rank
#print axioms Rank41.Motion.vary_kernel
