import ColAlgebra
import ColumnExclusion

/-! # Equality in the eight-dimensional square count -/

noncomputable section
namespace Rank41.Column
open Module Matrix Rank41.Incidence

open Restriction Pencil Radial


variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem beta_invertible {L : Submodule ℂ (ι → ℂ)} (one : (1 : ι → ℂ) ∈ L)
    (mul : ∀ a ∈ L, ∀ b ∈ L, a*b ∈ L) {β : ι → ℂ} (sq : β*β ∈ L)
    (inj : ∀ a ∈ L, β * a = 0 → a = 0) : ∀ i, β i ≠ 0 := by
  let F := ((LinearMap.mulLeft ℂ (β*β)).domRestrict L).codRestrict L
    (fun x => mul _ sq _ x.property)
  have h : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a k
    have t : β*β*a.val = 0 := congrArg Subtype.val k
    apply Subtype.ext
    apply inj _ a.property
    funext i
    have e := congrFun t i
    simp only [Pi.mul_apply,Pi.zero_apply,mul_eq_zero] at e ⊢
    tauto
  obtain ⟨a,k⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp h ⟨1,one⟩
  intro i z
  have b : β*β*a.val = 1 := congrArg Subtype.val k
  have g := congrFun b i
  simp [z] at g

omit [Fintype ι] [DecidableEq ι] in
theorem two_parts {L : Submodule ℂ (ι → ℂ)}
    (mul : ∀ a ∈ L, ∀ b ∈ L, a*b ∈ L) {β : ι → ℂ} (sq : β*β ∈ L)
    {a b : ι → ℂ} (ha : a ∈ L ⊔ L.map (LinearMap.mulLeft ℂ β))
    (hb : b ∈ L ⊔ L.map (LinearMap.mulLeft ℂ β)) :
    a*b ∈ L ⊔ L.map (LinearMap.mulLeft ℂ β) := by
  obtain ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨u,hu,_,⟨v,hv,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hb
  refine Submodule.mem_sup.mpr ⟨x*u+(β*β)*(y*v),
    L.add_mem (mul _ hx _ hu) (mul _ sq _ (mul _ hy _ hv)),_,⟨x*v+y*u,
      L.add_mem (mul _ hx _ hv) (mul _ hy _ hu),rfl⟩,?_⟩
  simp only [LinearMap.mulLeft_apply]
  ring

theorem weighted_algebra (W : (ι → ℂ) →ₗ[ℂ] Mat4) (A : V →ₗ[ℂ] ι → ℂ)
    (β : ι → ℂ) (h : V) (nh : h ≠ 0) (one : (1 : ι → ℂ) ∈ LinearMap.range A)
    (square : ∀ x y, W (A x * A y) = 0) (cross : ∀ x, W (β * A x) = vecMulVec x h)
    (zero : W (β*β) = 0) (size : Fintype.card ι ≤ 10)
    (lo : 6 ≤ finrank ℂ (LinearMap.range W)) :
    (∀ i, β i ≠ 0) ∧ ∃ s : Finset ι, 6 ≤ s.card ∧
      ∀ i ∈ s, ∃ x, W (Pi.single i 1) = vecMulVec x h := by
  let L := LinearMap.range A
  let B := (LinearMap.mulLeft ℂ β).comp A
  have ib : Function.Injective (W.comp B) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    exact (vecMulVec_eq_zero.mp ((cross x).symm.trans e)).resolve_right nh
  have ia : Function.Injective A := fun _ _ e =>
    ib (congrArg (fun a => W (β * a)) e)
  have dl : finrank ℂ L = 4 := (LinearMap.finrank_range_of_inj ia).trans dimV
  have sub : L ≤ LinearMap.ker W := by
    obtain ⟨z,hz⟩ := one
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (by simpa only [hz,mul_one] using square x z)
  have d := W.finrank_range_add_finrank_ker
  rw [finrank_pi] at d
  have eq : L = LinearMap.ker W := Submodule.eq_of_le_of_finrank_le sub (by omega)
  have mul (a) (ha : a ∈ L) (b) (hb : b ∈ L) : a*b ∈ L := by
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    rw [eq,LinearMap.mem_ker]
    exact square x y
  have z : β*β ∈ L := eq.ge (LinearMap.mem_ker.mpr zero)
  constructor
  · apply beta_invertible one mul z
    rintro _ ⟨x,rfl⟩ hx
    have t : x = 0 := ib (show W (β * A x) = W (β * A 0) by rw [hx,map_zero A,mul_zero])
    rw [t,map_zero]
  let T := L ⊔ L.map (LinearMap.mulLeft ℂ β)
  have s : LinearMap.range (W.comp B) ≤ T.map W := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,Submodule.mem_sup_right ⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩
  have e := Submodule.finrank_mono s
  rw [LinearMap.finrank_range_of_inj ib,dimV,← LinearMap.range_domRestrict] at e
  have g : L ≤ (LinearMap.ker (W.domRestrict T)).map T.subtype := by
    intro x hx
    exact ⟨⟨x,Submodule.mem_sup_left hx⟩,sub hx,rfl⟩
  have k := Submodule.finrank_mono g
  rw [Submodule.finrank_map_subtype_eq,dl] at k
  have y := (W.domRestrict T).finrank_range_add_finrank_ker
  obtain ⟨s,p,q⟩ := count_axes T (fun _ u _ v => two_parts mul z u v)
  refine ⟨s,by omega,fun i hi => ?_⟩
  obtain ⟨x,hx,_,⟨_,⟨v,rfl⟩,rfl⟩,w⟩ := Submodule.mem_sup.mp (q i hi)
  refine ⟨v,?_⟩
  rw [← w,map_add,LinearMap.mem_ker.mp (sub hx),zero_add,LinearMap.mulLeft_apply,cross]

end Rank41.Column

#print axioms Rank41.Column.weighted_algebra
