import OuterFiber

/-! # Two and three directional rank tests -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion

open Filter Motion


variable {Q : Type} [AddCommMonoid Q] [Module ℂ Q] [Module.Finite ℂ Q]
  (f g h : V →ₗ[ℂ] Q)

theorem two_test (kill : ∀ u, f u = 0 → g u = 0 → u = 0) :
    2 ≤ finrank ℂ Q := by
  let : AddCommGroup Q := Module.addCommMonoidToAddCommGroup ℂ
  have a : Function.Injective (f.prod g) := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun u e => kill u (congrArg Prod.fst e) (congrArg Prod.snd e)
  have b := LinearMap.finrank_le_finrank_of_injective a
  rw [dimV,finrank_prod] at b
  omega

theorem three_test (kill : ∀ u v w, f u + g v = 0 → h u = g w → h v + f w = 0 →
    u = 0 ∧ v = 0) : 4 ≤ finrank ℂ Q := by
  let : AddCommGroup Q := Module.addCommMonoidToAddCommGroup ℂ
  let L := f.coprod g
  let M := f.prod g
  have b : rk L ≤ 2 * rk M := by
    have sub : LinearMap.range L ≤ LinearMap.range f ⊔ LinearMap.range g :=
      by rintro _ ⟨⟨a,b⟩,rfl⟩; exact Submodule.add_mem_sup ⟨a,rfl⟩ ⟨b,rfl⟩
    have w := Submodule.finrank_mono sub
    have a := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
    have p : rk f ≤ rk M := rk_mono (fun _ e => congrArg Prod.fst e)
    have q : rk g ≤ rk M := rk_mono (fun _ e => congrArg Prod.snd e)
    unfold rk at *
    omega
  let R : (V × V) × V →ₗ[ℂ] Q × Q × Q :=
    (L.comp (LinearMap.fst ℂ _ _)).prod
      (((h.comp (LinearMap.fst ℂ _ _)).coprod (-g)).prod
        ((h.comp (LinearMap.snd ℂ _ _)).coprod f))
  let inj := (LinearMap.snd ℂ (V × V) V).domRestrict (LinearMap.ker R)
  have a (z : LinearMap.ker R) : z.val.1 = 0 := by
    obtain ⟨⟨⟨u,v⟩,w⟩,e⟩ := z
    change (f u + g v,h u + -(g w),h v + f w) = (0,0,0) at e
    simp only [Prod.mk.injEq,← sub_eq_add_neg,sub_eq_zero] at e
    exact Prod.ext (kill u v w e.1 e.2.1 e.2.2).1 (kill u v w e.1 e.2.1 e.2.2).2
  have nj : Function.Injective inj := fun z t e =>
    Subtype.ext (Prod.ext ((a z).trans (a t).symm) e)
  have le : LinearMap.range inj ≤ LinearMap.ker M := by
    rintro _ ⟨z,rfl⟩
    have e : h z.val.1.1 + -(g z.val.2) = 0 ∧ h z.val.1.2 + f z.val.2 = 0 :=
      ⟨congrArg Prod.fst (congrArg Prod.snd (show R z.val = 0 from z.property)),
        congrArg Prod.snd (congrArg Prod.snd (show R z.val = 0 from z.property))⟩
    simp [a z] at e
    exact Prod.ext e.2 e.1
  have k := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj nj] at k
  have l := M.finrank_range_add_finrank_ker
  rw [dimV] at l
  have z := R.finrank_range_add_finrank_ker
  rw [finrank_prod,finrank_prod,dimV] at z
  have up : rk R ≤ rk L + (finrank ℂ Q + finrank ℂ Q) := by
    apply (rk_prod _ _).trans
    apply Nat.add_le_add (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))
    rw [← finrank_prod]
    exact Submodule.finrank_le _
  have t := Submodule.finrank_le (LinearMap.range L)
  unfold rk at *
  omega

end Rank41.Restriction

#print axioms Rank41.Restriction.two_test
#print axioms Rank41.Restriction.three_test
