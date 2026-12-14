import CubeRows

/-! # The triangular fixed-space estimate -/

noncomputable section
namespace Rank41.Triangular
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    (D : V →ₗ[ℂ] V) (Θ : Mat4 →ₗ[ℂ] Mat4) (X : A →ₗ[ℂ] Cube)

def Fixed : Prop := ∀ a u, X a u = Θ (swap (D u) (X a))

abbrev sliceAt (u : V) : A →ₗ[ℂ] Mat4 := (LinearMap.applyₗ u).comp X

theorem slice_bound (f : Fixed D Θ X) (W : Submodule ℂ V)
    (z : ∀ a, W ≤ LinearMap.ker (X a)) (u : V) :
    rk (sliceAt X u) ≤ min ((4 - finrank ℂ W) * 4) (rk Θ) := by
  let L := rows.comp ((swap (D u)).comp X)
  have h : ∀ a, W ≤ LinearMap.ker (L a) := by
    intro a w hw
    change vecMul w (swap (D u) (X a)) = 0
    rw [swap_dot,show X a w = 0 from z a hw,vecMul_zero]
  have b := rk_vanish L W h
  rw [show finrank ℂ V = 4 by simp [V,V4]] at b
  apply le_min
  · apply le_trans _ b
    apply rk_mono
    intro a ha
    change X a u = 0
    rw [f,show swap (D u) (X a) = 0 from rows_injective (ha.trans (map_zero rows).symm),
      map_zero]
  · apply Submodule.finrank_mono
    rintro _ ⟨a,rfl⟩
    exact ⟨_,(f a u).symm⟩

def stair (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => min ((k+1)*4) t + stair t k

theorem staircase (f : Fixed D Θ X) (inj : Function.Injective X) (k : ℕ)
    (W : Submodule ℂ V) (dim : k + finrank ℂ W = 4) (z : ∀ a, W ≤ LinearMap.ker (X a)) :
    finrank ℂ A ≤ stair (rk Θ) k := by
  induction k generalizing A W with
  | zero =>
    have eq : W = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa [V,V4] using dim)
    have tr : Subsingleton A := ⟨fun x y => inj (by
      apply LinearMap.ext
      intro u
      have hu : u ∈ W := by rw [eq]; trivial
      exact (show X x u = 0 from z x hu).trans (show X y u = 0 from z y hu).symm)⟩
    rw [stair]
    by_contra! gt
    exact (not_nontrivial_iff_subsingleton.mpr tr) (finrank_pos_iff.mp gt)
  | succ k ih =>
    obtain ⟨u,hu⟩ := W.exists_of_finrank_lt (by
      rw [show finrank ℂ V = 4 by simp [V,V4]]
      omega)
    have nu : u ∉ W := by simpa using hu 1 one_ne_zero
    let L := sliceAt X u
    let Y := X.domRestrict (LinearMap.ker L)
    have fy : Fixed D Θ Y := fun a => f a.val
    have jy : Function.Injective Y := fun _ _ h => Subtype.ext (inj h)
    have tr : ∀ a, W ⊔ Submodule.span ℂ {u} ≤ LinearMap.ker (Y a) :=
      fun a => sup_le (z a.val) ((Submodule.span_singleton_le_iff_mem _ _).mpr a.property)
    have recBound := ih Y fy jy _ (by rw [Submodule.finrank_sup_span_singleton nu]; omega) tr
    have first := slice_bound D Θ X f W z u
    have ra : rk (sliceAt X u) + finrank ℂ (LinearMap.ker L) = finrank ℂ A :=
      L.finrank_range_add_finrank_ker
    rw [stair]
    omega

theorem three_limit (f : Fixed D Θ X) (inj : Function.Injective X) (rd : rk D = 3) :
    finrank ℂ A ≤ 24 ∧ finrank ℂ A ≤ rk Θ + 12 := by
  have dim := D.finrank_range_add_finrank_ker
  rw [show finrank ℂ V = 4 by simp [V,V4]] at dim
  have z (a : A) : LinearMap.ker D ≤ LinearMap.ker (X a) := by
    intro u hu
    rw [LinearMap.mem_ker,f,show D u = 0 from hu,swap_zero,map_zero]
  have recBound := staircase D Θ X f inj 3 (LinearMap.ker D) (by unfold rk at rd; omega) z
  simp only [stair] at recBound
  omega

end Rank41.Triangular

#print axioms Rank41.Triangular.three_limit
