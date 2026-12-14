import DualMatrices
import FourSliceBound

/-! # Simultaneous output tests over an arbitrary index set -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence


variable {ι X : Type} (W : ι → Mat4)

def screen : Mat4 →ₗ[ℂ] (ι → ℂ) := LinearMap.pi fun i => pairing (W i)
def scan (h : V) : Mat4 →ₗ[ℂ] V →ₗ[ℂ] (ι → ℂ) :=
  (((screen W).comp (colOuter h)).compRight ℂ).comp applyMat

theorem scan_apply (h : V) (M : Mat4) (z : V) (i : ι) :
    scan W h M z i = (M *ᵥ z) ⬝ᵥ (W i *ᵥ h) := pairing_outer _ _ _

theorem screen_rank : rk (screen W) = finrank ℂ (Submodule.span ℂ (Set.range W)) := by
  let D := Submodule.span ℂ (Set.range W)
  have eq : LinearMap.ker (screen W) = orthMat D := by
    ext M
    rw [orthMat_iff]
    constructor
    · intro h
      have k : D ≤ LinearMap.ker (pairing M) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact (pairing_swap _ _).trans (congrFun (show screen W M = 0 from h) i)
      exact fun A a => k a
    intro h
    exact LinearMap.mem_ker.mpr (funext fun i =>
      (pairing_swap _ _).trans (h _ (Submodule.subset_span ⟨i,rfl⟩)))
  have a := (screen W).finrank_range_add_finrank_ker
  rw [dimM,eq] at a
  exact Nat.add_right_cancel (a.trans (orthMat_dim D).symm)

def screenFamily : (V →ₗ[ℂ] LinearMap.range (screen W)) →ₗ[ℂ] V →ₗ[ℂ] (ι → ℂ) :=
  (LinearMap.range (screen W)).subtype.compRight ℂ

theorem screen_family_rank : finrank ℂ (LinearMap.range (screenFamily W)) = 4 * finrank ℂ (Submodule.span ℂ (Set.range W)) := by
  have j : Function.Injective (screenFamily W) := by
    intro a b h
    exact LinearMap.ext fun z => Subtype.ext (LinearMap.congr_fun h z)
  rw [LinearMap.finrank_range_of_inj j,finrank_linearMap,dimV,← screen_rank]

variable [AddCommGroup X] [Module ℂ X] (B : X →ₗ[ℂ] V →ₗ[ℂ] (ι → ℂ))

theorem screen_family_sub (h : ∀ u M, scan W u M ∈ LinearMap.range B) :
    LinearMap.range (screenFamily W) ≤ LinearMap.range B := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨p,hp⟩ := (screen W).rangeRestrict.exists_rightInverse_of_surjective
    (screen W).range_rangeRestrict
  let L := p.comp x
  let M := fun i : Fin 4 => ((atCol (Pi.single i 1)).comp L).toMatrix'
  have split (z : V) : ∑ i, vecMulVec (M i *ᵥ z) (Pi.single i 1 : V) = L z := by
    ext i j
    rw [Matrix.sum_apply,Finset.sum_eq_single j]
    · simp [M,LinearMap.toMatrix'_mulVec,vecMulVec_apply]
    · intro b _ nb
      simp [vecMulVec_apply,Pi.single_eq_of_ne (Ne.symm nb)]
    · simp
  have eq : (∑ i, scan W (Pi.single i 1) (M i)) = screenFamily W x := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.sum_apply]
    change ∑ i, screen W (vecMulVec (M i *ᵥ z) (Pi.single i 1)) = _
    rw [← map_sum,split]
    exact congrArg Subtype.val (LinearMap.congr_fun hp (x z))
  rw [← eq]
  exact Submodule.sum_mem _ (fun _ _ => h _ _)

end Rank41

#print axioms Rank41.screen_family_rank
#print axioms Rank41.screen_family_sub
