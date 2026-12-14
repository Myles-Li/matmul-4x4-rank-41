import MatrixSupports
import ExchangeThree

/-! # Matrices with image in a fixed space -/

noncomputable section
namespace Rank41
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable (D : Submodule ℂ V)

def columnsIn : Submodule ℂ Mat4 where
  carrier := {B | ∀ v : V, B *ᵥ v ∈ D}
  zero_mem' := by intro v; rw [zero_mulVec]; exact D.zero_mem
  add_mem' := by
    intro M N hm hn v
    rw [add_mulVec]
    exact D.add_mem (hm v) (hn v)
  smul_mem' := by
    intro c M hm v
    rw [smul_mulVec]
    exact D.smul_mem _ (hm v)

theorem columnsIn_iff (B : Mat4) : B ∈ columnsIn D ↔ cols B ≤ D :=
  ⟨fun h _ ⟨v,e⟩ => e ▸ h v,fun h v => h (cols_mem B v)⟩

theorem outer_columns {D : Submodule ℂ V} {v : V} (hv : v ∈ D) (u : V) :
    vecMulVec v u ∈ columnsIn D := by
  intro w
  rw [outer_apply]
  exact D.smul_mem _ hv

theorem columns_dim : finrank ℂ (columnsIn D) = 4 * finrank ℂ D := by
  let L := contain (applyMat.domRestrict (columnsIn D)) D (fun M => M.property)
  have inj : Function.Injective L := by
    intro M N eq
    apply Subtype.ext
    apply applyMat_inj
    apply LinearMap.ext
    intro v
    exact congrArg (fun u : D => u.val) (LinearMap.congr_fun eq v)
  have su : Function.Surjective L := by
    intro f
    let M := (D.subtype.comp f).toMatrix'
    have e (v : V) : M *ᵥ v = (f v).val := LinearMap.toMatrix'_mulVec _ _
    have m : M ∈ columnsIn D := fun v => (e v).symm ▸ (f v).property
    exact ⟨⟨M,m⟩,LinearMap.ext (fun v => Subtype.ext (e v))⟩
  have h := (LinearEquiv.ofBijective L ⟨inj,su⟩).finrank_eq
  rw [finrank_linearMap,dimV] at h
  exact h

theorem annihilate_columns {k : ℕ} (L : Mat ℂ k 4) (z : ∀ v ∈ D, L *ᵥ v = 0)
    (B : Mat4) (h : B ∈ columnsIn D) : L * B = 0 := by
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec,zero_mulVec]
  exact z _ (h v)

end Rank41

#print axioms Rank41.columns_dim
