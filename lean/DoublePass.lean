import DoubleRecode

/-! # The two projections in fixed coordinates -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


variable {U W : Type} [AddCommMonoid U] [Module ℂ U] [AddCommMonoid W] [Module ℂ W]

def rebase (i : X ≃ₗ[ℂ] U) (j : X ≃ₗ[ℂ] W) (K : W →ₗ[ℂ] U) : End ℂ X :=
  i.symm.toLinearMap.comp (K.comp j.toLinearMap)

theorem rebase_at (i : X ≃ₗ[ℂ] U) (j : X ≃ₗ[ℂ] W) (K : W →ₗ[ℂ] U) (x : X) :
    i (rebase i j K x) = K (j x) := i.apply_symm_apply _

theorem rebase_pass (i : X ≃ₗ[ℂ] U) (j : X ≃ₗ[ℂ] W)
    {A : V →ₗ[ℂ] End ℂ U} {B : V →ₗ[ℂ] End ℂ W} {K : W →ₗ[ℂ] U}
    (h : ∀ a x, K (B a x) = A a (K x)) (a : V) (x : X) :
    rebase i j K (change j B a x) = change i A a (rebase i j K x) := by
  apply i.injective
  rw [rebase_at,change_eval,change_eval,rebase_at,h]

namespace Chart
variable (d : Chart t) (i : X ≃ₗ[ℂ] third t) (j : X ≃ₗ[ℂ] d.thirdMatch)

def pairCode := ((firstCode i).comp (rebase i j d.firstPart)).prod
  ((firstCode i).comp (rebase i j d.lastPart))

theorem pairCode_at (x : X) :
    d.pairCode i j x = both (Tensor 40) r.y (j x).val := by
  have l := LinearMap.congr_fun (congrArg Subtype.val (rebase_at i j d.firstPart x)) r.y
  have m := LinearMap.congr_fun (congrArg Subtype.val (rebase_at i j d.lastPart x)) r.y
  exact Prod.ext l m

theorem pair_sur : LinearMap.range (d.pairCode i j) = d.secondMatch := by
  rw [← d.third_exact.2.2]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,(j x).property,(d.pairCode_at i j x).symm⟩
  rintro _ ⟨v,h,rfl⟩
  obtain ⟨x,k⟩ := j.surjective ⟨v,h⟩
  exact ⟨x,(d.pairCode_at i j x).trans (congrArg (both (Tensor 40) r.y)
    (congrArg Subtype.val k))⟩

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.rebase_pass
#print axioms Rank41.Ten.Chart.pair_sur
