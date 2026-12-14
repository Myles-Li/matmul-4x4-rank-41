import PencilGrowth

/-! # A ternary pencil of injections needs two extra target dimensions -/

noncomputable section
namespace Rank41.LinearPencil
open Module Matrix Rank41.Incidence

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

/-- The two Hom spaces have the same dimension. -/
def cross (f g : X →ₗ[ℂ] Y) : (Y →ₗ[ℂ] X) →ₗ[ℂ] X →ₗ[ℂ] Y where
  toFun M := f.comp (M.comp g) - g.comp (M.comp f)
  map_add' a b := by ext x; simp; abel
  map_smul' c a := by ext x; simp [smul_sub]

theorem cross_inj {f g : X →ₗ[ℂ] Y} (p : Free f g) (size : finrank ℂ Y ≤ finrank ℂ X + 1) :
    Function.Injective (cross f g) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro M h
  exact cancel p size M (fun x => sub_eq_zero.mp (LinearMap.congr_fun h x))

theorem ternary (f g h : X →ₗ[ℂ] Y)
    (pos : 0 < finrank ℂ X) (p : Free f g) (q : ∀ t : ℂ, Free f (h - t • g)) :
    finrank ℂ X + 2 ≤ finrank ℂ Y := by
  by_contra! bad
  have size : finrank ℂ Y ≤ finrank ℂ X + 1 := by omega
  have rank := LinearMap.finrank_le_finrank_of_injective p.left
  have a : 0 < finrank ℂ (Y →ₗ[ℂ] X) := by
    rw [finrank_linearMap]
    exact Nat.mul_pos (pos.trans_le rank) pos
  have b : finrank ℂ (X →ₗ[ℂ] Y) ≤ finrank ℂ (Y →ₗ[ℂ] X) := by
    rw [finrank_linearMap,finrank_linearMap,Nat.mul_comm]
  rcases singular_member (cross f g) (cross f h) a b with ⟨M,n,e⟩ | ⟨t,M,n,e⟩
  · exact n (cross_inj p size (e.trans (map_zero _).symm))
  apply n
  apply cross_inj (q t) size
  have id : cross f (h - t • g) M = cross f h M - t • cross f g M := by
    apply LinearMap.ext
    intro x
    simp [cross,smul_sub]
    abel
  rw [id,e,sub_self,map_zero]

variable {Z : Type} [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

theorem three_inputs (P : Z → X →ₗ[ℂ] Y)
    (lin : ∀ a b : Z, ∀ t : ℂ, ∀ u : X, P (b - t • a) u = P b u - t • P a u)
    (nj : ∀ z : Z, z ≠ 0 → Function.Injective (P z))
    (pos : 0 < finrank ℂ X) (dim : finrank ℂ Z = 3) :
    finrank ℂ X + 2 ≤ finrank ℂ Y := by
  let L : (Fin 3 → ℂ) ≃ₗ[ℂ] Z := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_pi,Fintype.card_fin,dim])
  let δ (i : Fin 3) : Z := L (Pi.single i 1)
  have atδ (i : Fin 3) : L.symm (δ i) = Pi.single i 1 := L.symm_apply_apply _
  have nz (i : Fin 3) : δ i ≠ 0 := by
    intro e
    have h := atδ i
    rw [e,map_zero] at h
    simpa using congrFun h i
  have free (a : Z) (ha : a ≠ 0) (h : ∀ c : ℂ, a - c • δ 0 ≠ 0) :
      Free (P (δ 0)) (P a) := by
    refine ⟨nj _ (nz 0),nj _ ha,?_⟩
    intro t u eq
    apply nj _ (h t)
    rw [lin,eq,sub_self,map_zero]
  apply ternary (P (δ 0)) (P (δ 1)) (P (δ 2)) pos
  · apply free _ (nz 1)
    intro c eq
    have h := congrArg L.symm eq
    rw [map_sub,map_smul,atδ,atδ,map_zero] at h
    simpa [Pi.single_apply] using congrFun h 1
  intro t
  rw [← show P (δ 2 - t • δ 1) = P (δ 2) - t • P (δ 1) from LinearMap.ext (lin _ _ _)]
  apply free
  · intro eq
    have h := congrArg L.symm eq
    rw [map_sub,map_smul,atδ,atδ,map_zero] at h
    simpa [Pi.single_apply] using congrFun h 2
  intro c eq
  have h := congrArg L.symm eq
  rw [map_sub,map_sub,map_smul,map_smul,atδ,atδ,atδ,map_zero] at h
  simpa [Pi.single_apply] using congrFun h 2

end Rank41.LinearPencil

#print axioms Rank41.LinearPencil.ternary
#print axioms Rank41.LinearPencil.three_inputs
