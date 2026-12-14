import RankSeparator
import NormalSpace

/-! # Finiteness of the normals that admit no supported variation -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


open Pencil

section
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y]
    (F : V →ₗ[ℂ] X →ₗ[ℂ] Y) (y : V) (H : Submodule ℂ X) (P : Submodule ℂ V)

def rigid : Set (Submodule ℂ V) :=
  {D | ∃ b : V, ∃ x : X, D = normalSpace y b ∧ FreeRow y b ∧ b ∈ P ∧ x ∈ H ∧
    F y x = 0 ∧ F b x = 0 ∧ ∀ c ∈ P, F c x ∈ H.map (F b) → c ∈ D}

def augmented (b : V) : (X × ℂ) →ₗ[ℂ] V →ₗ[ℂ] (Y ⧸ H.map (F b)) × (V ⧸ P) where
  toFun u := ((H.map (F b)).mkQ.comp (F.flip u.1)).prod (u.2 • P.mkQ)
  map_add' u v := by
    apply LinearMap.ext
    intro c
    apply Prod.ext <;> simp [add_smul]
  map_smul' a u := by
    apply LinearMap.ext
    intro c
    apply Prod.ext <;> simp [mul_smul]

omit [FiniteDimensional ℂ X] in
theorem augmented_zero (b : V) (x : X) (c : V) :
    augmented F H P b (x,1) c = 0 ↔ F c x ∈ H.map (F b) ∧ c ∈ P := by
  change ((H.map (F b)).mkQ (F c x),(1:ℂ) • P.mkQ c) = (0,0) ↔ _
  rw [one_smul,Prod.mk.injEq,Submodule.mkQ_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_eq_zero]

theorem rigid_finite (hy : y ≠ 0) (mem : y ∈ P) : (rigid F y H P).Finite := by
  classical
  let I := ↥(rigid F y H P)
  have data (i : I) := (show ∃ b : V, ∃ x : X, i.val = normalSpace y b ∧ FreeRow y b ∧
      b ∈ P ∧ x ∈ H ∧ F y x = 0 ∧ F b x = 0 ∧
      ∀ c ∈ P, F c x ∈ H.map (F b) → c ∈ i.val from i.property)
  choose b x form free bp xh y0 b0 fixed using data
  have dim (i : I) : finrank ℂ i.val = 2 := by rw [form i,dim_normalSpace hy (free i)]
  suffices Finite I from this
  apply finite_separation (fun i : I => (x i,(1:ℂ)))
  intro i
  let A := augmented F H P (b i)
  have big : 2 ≤ rk (A (x i,1)) := by
    have sub : LinearMap.ker (A (x i,1)) ≤ i.val := by
      intro c h
      obtain ⟨a,d⟩ := (augmented_zero F H P _ _ _).mp h
      exact fixed i _ d a
    have m := (Submodule.finrank_mono sub).trans (dim i).le
    have t := (A (x i,1)).finrank_range_add_finrank_ker
    rw [dimV] at t
    unfold rk
    omega
  obtain ⟨q,nq,kill⟩ := rank_minor A _ big
  refine ⟨q,nq,fun j ne => kill _ ?_⟩
  let K := LinearMap.ker (A (x j,1))
  have yk : y ∈ K := (augmented_zero F H P _ _ _).mpr
    ⟨by rw [y0 j]; exact Submodule.zero_mem _,mem⟩
  have ik : b i ∈ K := (augmented_zero F H P _ _ _).mpr ⟨⟨_,xh j,rfl⟩,bp i⟩
  have jk : b j ∈ K := (augmented_zero F H P _ _ _).mpr
    ⟨by rw [b0 j]; exact Submodule.zero_mem _,bp j⟩
  have l (u : I) (h : b u ∈ K) : u.val ≤ K := by
    rw [form u]
    exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr yk)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
  have lt : i.val < K := lt_of_le_of_ne (l i ik) (fun e => ne (Subtype.ext
    (Submodule.eq_of_le_of_finrank_le ((l j jk).trans e.ge) ((dim i).trans (dim j).symm).le)))
  have d := Submodule.finrank_lt_finrank_of_lt lt
  rw [dim i] at d
  have t := (A (x j,1)).finrank_range_add_finrank_ker
  rw [dimV] at t
  unfold K at d
  unfold rk
  omega

end

end Rank41.Radial

#print axioms Rank41.Radial.rigid_finite
