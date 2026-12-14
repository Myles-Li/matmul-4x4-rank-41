import WideVariation

/-! # When a matching map is supported on a single line -/

noncomputable section
namespace Rank41.Motion
open Module Matrix Rank41.Incidence

open Filter


open Pencil
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    {f g : T →ₗ[ℂ] Y} {R : T →ₗ[ℂ] V}

theorem narrow_variation (h : Vary f g R)
    (Z : Submodule ℂ Y) (small : finrank ℂ Z = 4) (hf : Function.Injective f)
    (line : ∀ u, f u ∈ Z ↔ R u = 0)
    (m : LinearMap.range g ≤ Z)
    {p q : T} (match0 : f p = g q) (ne : p.1 ≠ 0) : False := by
  let L := f.coprod (-g)
  let K := LinearMap.ker L
  have sub : LinearMap.range L ≤ LinearMap.range f ⊔ Z := by
    rintro _ ⟨⟨u,v⟩,rfl⟩
    exact Submodule.add_mem_sup ⟨u,rfl⟩ (Z.neg_mem (m ⟨v,rfl⟩))
  have d : finrank ℂ (LinearMap.ker R) + 2 ≤ finrank ℂ K := by
    have a := Submodule.finrank_mono sub
    have t := L.finrank_range_add_finrank_ker
    rw [finrank_prod,dimT] at t
    have r : LinearMap.range (f.domRestrict (LinearMap.ker R)) ≤ LinearMap.range f ⊓ Z := by
      rintro _ ⟨x,rfl⟩
      exact ⟨⟨x.val,rfl⟩,(line _).mpr x.property⟩
    have ink : Function.Injective (f.domRestrict (LinearMap.ker R)) :=
      fun _ _ e => Subtype.ext (hf e)
    have b := Submodule.finrank_mono r
    rw [LinearMap.finrank_range_of_inj ink] at b
    have c := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) Z
    rw [small,LinearMap.finrank_range_of_inj hf,dimT] at c
    unfold K
    omega
  let P := (LinearMap.fst ℂ T T).domRestrict K
  let Q := (LinearMap.snd ℂ T T).domRestrict K
  have eq (x : K) : f (P x) = g (Q x) :=
    sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact x.property)
  have iq : Function.Injective Q := by
    intro x y e
    exact Subtype.ext (Prod.ext (hf ((eq x).trans ((congrArg g e).trans (eq y).symm))) e)
  have k {u v} (t : f u = g v) : R u = 0 := (line u).mp (t.symm ▸ m ⟨v,rfl⟩)
  let A := R.comp Q
  have l : LinearMap.range A ≤ ray (R q) := by
    rintro _ ⟨x,rfl⟩
    have a := h _ _ _ _ match0 (eq x)
    rw [k match0,k (eq x),vecMulVec_zero,vecMulVec_zero,add_zero,add_zero] at a
    obtain ⟨v,hv⟩ := normalized_dot ne
    have t := congrArg (vecMul v) a
    rw [vecMul_vecMulVec,vecMul_vecMulVec,dotProduct_comm v p.1,hv,one_smul] at t
    exact Submodule.mem_span_singleton.mpr ⟨_,t.symm⟩
  have w := (Submodule.finrank_mono l).trans (dim_ray _)
  have j : LinearMap.range (Q.domRestrict (LinearMap.ker A)) ≤ LinearMap.ker R := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have a := Submodule.finrank_mono j
  rw [LinearMap.finrank_range_of_inj (f := Q.domRestrict (LinearMap.ker A))
    (fun _ _ e => Subtype.ext (iq e))] at a
  have t := A.finrank_range_add_finrank_ker
  omega

end Rank41.Motion

#print axioms Rank41.Motion.narrow_variation
