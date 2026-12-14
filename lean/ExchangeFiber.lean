import FiberCounts

/-! # Restricting the exchange estimate to the actual row fibre -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


open Pencil
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    {W : Submodule ℂ Mat4}

omit [FiniteDimensional ℂ A] in
theorem ray_rank (g : A →ₗ[ℂ] Mat4) {z : V} (nz : z ≠ 0) (s : ∀ x, g x ∈ W)
    (l : ∀ x v, g x *ᵥ v ∈ ray z) : rk g ≤ finrank ℂ (fiber W z) := by
  obtain ⟨q,h⟩ := normalized_dot nz
  have e (x) : vecMulVec z (vecMul q (g x)) = g x := by
    apply Matrix.mulVec_injective
    funext v
    rw [outer_apply,← dotProduct_mulVec]
    obtain ⟨c,f⟩ := Submodule.mem_span_singleton.mp (l x v)
    rw [← f,dotProduct_smul,dotProduct_comm q z,h,smul_eq_mul,mul_one]
  have le : LinearMap.range g ≤ LinearMap.range ((rowOuter z).domRestrict (fiber W z)) := by
    rintro _ ⟨x,rfl⟩
    have b : vecMul q (g x) ∈ fiber W z := (mem_fiber _).mpr (by rw [e]; exact s x)
    exact ⟨⟨_,b⟩,e x⟩
  exact (Submodule.finrank_mono le).trans (LinearMap.finrank_range_le _)

theorem exchange_fiber (m g : A →ₗ[ℂ] Mat4) {y : V} (ny : y ≠ 0)
    {z : perp y} (nz : z ≠ 0) (kills : ∀ x, m x *ᵥ z.val = 0)
    (im : ∀ x, vecMul y (g x) = 0) (e : ∀ x u, m x * g u = m u * g x)
    (big : 5 ≤ rk ((restrictY y).comp m)) (s : ∀ x, g x ∈ W) :
    rk g ≤ finrank ℂ (fiber W z.val) + 1 ∧
      (6 ≤ rk ((restrictY y).comp m) → rk g ≤ finrank ℂ (fiber W z.val)) := by
  let d := (restrictY y).comp m
  have hit : ∀ x v, applyMat.comp g x v ∈ perp y := fun x v => hitsY (im x) v
  let G := contain (applyMat.comp g) _ hit
  let S := Submodule.span ℂ {z}
  have one : finrank ℂ S = 1 := finrank_span_singleton nz
  have two : finrank ℂ (↥(perp y) ⧸ S) = 2 := by
    have u := S.finrank_quotient_add_finrank
    rw [perp_dim ny] at u
    omega
  have kl : ∀ x, S ≤ LinearMap.ker (d x) :=
    fun x => Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (kills x))
  let D := descend d S kl
  let H := (S.mkQ.compRight ℂ).comp G
  have big' : rk d ≤ rk D := by
    apply rk_mono
    intro x hx
    apply LinearMap.ext
    intro w
    exact LinearMap.congr_fun hx (S.mkQ w)
  have ex : Exchange.Symm D H := by
    intro x u v
    change m x *ᵥ (g u *ᵥ v) = m u *ᵥ (g x *ᵥ v)
    rw [mulVec_mulVec,mulVec_mulVec,e]
  have est := Exchange.bound D H two ex (by exact (by decide : 3 ≤ 5).trans (big.trans big'))
    (fun _ h => Exchange.separates D two (big.trans big') h)
  have le := rk_restrict H g
  have b : rk (g.domRestrict (LinearMap.ker H)) ≤ finrank ℂ (fiber W z.val) := by
    apply ray_rank _ (fun u => nz (Subtype.ext u)) (fun x => s x.val)
    intro x v
    have a : G x.val v ∈ S := (Submodule.Quotient.mk_eq_zero S).mp
      (LinearMap.congr_fun (show H x.val = 0 from x.property) v)
    obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp a
    exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val h⟩
  refine ⟨by omega,?_⟩
  intro a
  have z0 := est.2 (a.trans big')
  omega

end Rank41.Restriction

#print axioms Rank41.Restriction.exchange_fiber
