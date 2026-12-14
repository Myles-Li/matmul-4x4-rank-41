import SlotClass

/-! # At most two aligned input rows at a fully detected column -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence


theorem project_pair {y : V} (hy : y ≠ 0) {z : perp y} (nz : z ≠ 0) :
    ∃ b c : V, b ⬝ᵥ z.val = 0 ∧ c ⬝ᵥ z.val = 0 ∧ ∀ w : perp y,
      b ⬝ᵥ w.val = 0 → c ⬝ᵥ w.val = 0 → w ∈ Submodule.span ℂ {z} := by
  let S := Submodule.span ℂ {z}
  have t : finrank ℂ (↥(perp y) ⧸ S) = 2 := by
    have h := S.finrank_quotient_add_finrank
    rw [perp_dim hy,show finrank ℂ S = 1 from finrank_span_singleton nz] at h
    omega
  let e := (finBasisOfFinrankEq ℂ _ t).equivFun
  obtain ⟨p,hp⟩ := (perp y).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  let f := (e.toLinearMap.comp S.mkQ).comp p
  have a (i : Fin 2) : ∃ b : V, ∀ w : perp y, b ⬝ᵥ w.val = e (S.mkQ w) i := by
    obtain ⟨b,hb⟩ := dot_form ((LinearMap.proj i).comp f)
    refine ⟨b,fun w => ?_⟩
    rw [dotProduct_comm,← hb,LinearMap.comp_apply,show f w.val = e (S.mkQ w) from
      congrArg (fun v => e (S.mkQ v)) (show p w.val = w from LinearMap.congr_fun hp w)]
    rfl
  obtain ⟨b,hb⟩ := a 0
  obtain ⟨c,hc⟩ := a 1
  have z0 : S.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.mem_span_singleton_self _)
  refine ⟨b,c,by rw [hb,z0,map_zero]; rfl,by rw [hc,z0,map_zero]; rfl,?_⟩
  intro w u v
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ w = 0
  apply e.injective
  rw [map_zero]
  funext i
  fin_cases i
  · exact (hb w).symm.trans u
  · exact (hc w).symm.trans v

theorem invertible_line {X : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    (s : Submodule ℂ (V →ₗ[ℂ] X)) (small : finrank ℂ X ≤ 4)
    (inj : ∀ f ∈ s, f ≠ 0 → Function.Injective f) : finrank ℂ s ≤ 1 := by
  let : AddCommGroup X := Module.addCommMonoidToAddCommGroup ℂ
  by_cases h : s = ⊥
  · rw [h,finrank_bot]; decide
  obtain ⟨f,hf,nf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have sub : s ≤ Submodule.span ℂ {f} := by
    intro j hj
    obtain ⟨a,na,e⟩ | ⟨t,a,na,e⟩ := singular_member f j (by rw [dimV]; decide) (by rwa [dimV])
    · exact (na (inj _ hf nf (e.trans (map_zero _).symm))).elim
    have k : j - t • f = 0 := by
      by_contra ne
      have b : (j - t • f) a = 0 := sub_eq_zero.mpr e
      exact na (inj _ (s.sub_mem hj (s.smul_mem t hf)) ne (b.trans (map_zero _).symm))
    exact Submodule.mem_span_singleton.mpr ⟨t,(sub_eq_zero.mp k).symm⟩
  exact (Submodule.finrank_mono sub).trans (finrank_span_singleton nf).le

theorem pair_total {X Y : Type} [AddCommMonoid X] [Module ℂ X] [Module.Finite ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] [Module.Finite ℂ Y] (a : finrank ℂ X ≤ 1)
    (b : finrank ℂ Y ≤ 1) : finrank ℂ (X × Y) ≤ 2 := by
  let : AddCommGroup X := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup Y := Module.addCommMonoidToAddCommGroup ℂ
  rw [finrank_prod]
  exact Nat.add_le_add a b

namespace Radial
variable {n : ℕ} (r : Radial n) {z : perp r.y}

theorem slot_limit (g : r.Covered) (small : finrank ℂ r.simult ≤ 16)
    (nz : z ≠ 0) (see : Pencil.Sees r.F z.val) : finrank ℂ (r.slots z) ≤ 2 := by
  obtain ⟨b,c,bz,cz,p⟩ := project_pair r.g.toFrame.right_ne nz
  have dim : finrank ℂ r.extra ≤ 4 := by have t := r.dim_extra; omega
  have one (t : V) (tz : t ⬝ᵥ z.val = 0) : finrank ℂ (LinearMap.range (r.spoke g tz)) ≤ 1 := by
    apply invertible_line _ dim
    rintro _ ⟨u,rfl⟩
    exact r.spoke_inj g small nz see tz u
  let L := (r.spoke g bz).rangeRestrict.prod (r.spoke g cz).rangeRestrict
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro u hu
    by_contra ne
    obtain ⟨w,nw,h⟩ := r.spoke_kernel g small nz see u ne
    have x : r.spoke g bz u = 0 := congrArg Subtype.val (congrArg Prod.fst hu)
    have y : r.spoke g cz u = 0 := congrArg Subtype.val (congrArg Prod.snd hu)
    apply nw
    exact p w ((smul_eq_zero.mp ((h _ bz r.x).mp (by rw [x,LinearMap.zero_apply]))).resolve_right
      r.g.toFrame.left_ne) ((smul_eq_zero.mp ((h _ cz r.x).mp
        (by rw [y,LinearMap.zero_apply]))).resolve_right r.g.toFrame.left_ne)
  have e := LinearMap.finrank_le_finrank_of_injective inj
  exact e.trans (pair_total (one b bz) (one c cz))

end Radial

end Rank41

#print axioms Rank41.project_pair
#print axioms Rank41.invertible_line
#print axioms Rank41.Radial.slot_limit
