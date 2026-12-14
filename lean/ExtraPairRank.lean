import ExtraTwoWay

/-! # Simultaneous first-order motion of both plane normals -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter


variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (A : V →ₗ[ℂ] X →ₗ[ℂ] Y) {y b : V}

def MaxPair (y b : V) := ∀ a c, rk ((A a).prod (A c)) ≤ rk ((A y).prod (A b))

theorem max_select [FiniteDimensional ℂ Y] :
    Selectable (fun y => ∃ b, MaxPair A y b) := by
  let e := (Module.finBasis ℂ X).equivFun
  let f := (Module.finBasis ℂ Y).equivFun
  let _ : NormedAddCommGroup X := NormedAddCommGroup.induced _ _ e e.injective
  let _ : NormedSpace ℂ X := NormedSpace.induced ℂ _ _ e
  let _ : NormedAddCommGroup Y := NormedAddCommGroup.induced _ _ f f.injective
  let _ : NormedSpace ℂ Y := NormedSpace.induced ℂ _ _ f
  let L : V →ₗ[ℂ] X →ₗ[ℂ] (Y × Y) := (LinearMap.compRight ℂ (LinearMap.inl ℂ Y Y)).comp A
  let R : V →ₗ[ℂ] X →ₗ[ℂ] (Y × Y) := (LinearMap.compRight ℂ (LinearMap.inr ℂ Y Y)).comp A
  have h := pair_peak (fun _ : Unit => 0) (fun _ => L) (fun _ => R)
  have v (u w) : L u + R w = (A u).prod (A w) := by
    apply LinearMap.ext
    intro x
    change (A u x,0) + (0,A w x) = _
    rw [Prod.mk_add_mk,add_zero,zero_add]
    rfl
  unfold PairPeak at h
  simp only [zero_add,v] at h
  have k : (fun y => ∀ _ : Unit, ∃ b, MaxPair A y b) = (fun y => ∃ b, MaxPair A y b) :=
    funext fun y => propext ⟨fun p => p (),fun p _ => p⟩
  rw [← k]
  exact h

theorem max_general (h : ∃ b, MaxPair A y b) : General (MaxPair A y) := by
  refine ⟨h,?_⟩
  intro v hv w
  let L := (A y).prod (A v)
  let D := (0 : X →ₗ[ℂ] Y).prod (A w)
  have k := (inv_injective (G := ℂ)).tendsto_cofinite.eventually (affine_test L D 0)
  filter_upwards [k,eventually_cofinite_ne 0] with t ht nt
  rw [zero_smul,sub_zero] at ht
  intro p q
  apply ((hv p q).trans ht).trans
  apply rk_mono
  intro x hx
  obtain ⟨l,u⟩ := Prod.mk.inj (show (A y x,A (w-t • v) x) = (0,0) from hx)
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,sub_eq_zero] at u
  change (A y x,A v x) - t⁻¹ • ((0:Y),A w x) = 0
  rw [Prod.smul_mk,smul_zero,l,u,inv_smul_smul₀ nt,sub_self]

theorem max_lift (h : MaxPair A y b) {x : X} (l : A y x = 0) (m : A b x = 0) (a c : V) :
    ∃ w, A y w + A a x = 0 ∧ A b w + A c x = 0 := by
  let L := (A y).prod (A b)
  let D := (A a).prod (A c)
  have k : ∀ᶠ t : ℂ in cofinite, rk (D-t • L) ≤ rk L := by
    filter_upwards with t
    rw [show D-t • L = (A (a-t • y)).prod (A (c-t • b)) by
      rw [map_sub,map_sub,map_smul,map_smul]; rfl]
    exact h _ _
  obtain ⟨w,e⟩ := vary_kernel L D k (x := x) (Prod.ext l m)
  exact ⟨-w,by rw [map_neg,show A y w = A a x from congrArg Prod.fst e,neg_add_cancel],
    by rw [map_neg,show A b w = A c x from congrArg Prod.snd e,neg_add_cancel]⟩

end Rank41.Extra

#print axioms Rank41.Extra.max_select
#print axioms Rank41.Extra.max_lift
