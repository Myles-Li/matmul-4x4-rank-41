import BinaryMap

/-! # A first-order chain for a pencil with only one singular member -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence


theorem pencil_chain {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V] [Module.Finite ℂ U] (A B : U →ₗ[ℂ] V)
    (a : Function.Bijective A) (b : B ≠ 0)
    (k : ∀ t : ℂ, t ≠ 0 → Function.Injective (B - t • A)) :
    ∃ u v, u ≠ 0 ∧ B u = 0 ∧ B v = A u := by
  let e := LinearEquiv.ofBijective A a
  let M := e.symm.toLinearMap.comp B
  have act (x) : A (M x) = B x := e.apply_symm_apply _
  have p : LinearMap.range M ≠ ⊥ := by
    intro d
    apply b
    ext1 x
    rw [← act,LinearMap.range_eq_bot.mp d,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
  have : Nontrivial (LinearMap.range M) := Submodule.nontrivial_iff_ne_bot.mpr p
  let N := M.rangeRestrict.domRestrict (LinearMap.range M)
  obtain ⟨t,h⟩ := Module.End.exists_eigenvalue N
  obtain ⟨u,hu⟩ := h.exists_hasEigenvector
  have eq : M u.val = t • u.val := congrArg Subtype.val hu.apply_eq_smul
  have ne : u.val ≠ 0 := fun f => hu.2 (Subtype.ext f)
  have bu : B u.val = t • A u.val := by rw [← act,eq,map_smul]
  have m : t = 0 := by
    by_contra nt
    exact ne ((injective_iff_map_eq_zero _).mp (k t nt) _ (sub_eq_zero.mpr bu))
  obtain ⟨v,hv⟩ := u.property
  exact ⟨u.val,v,ne,by rw [bu,m,zero_smul],by rw [← act,hv]⟩

end Rank41

#print axioms Rank41.pencil_chain
