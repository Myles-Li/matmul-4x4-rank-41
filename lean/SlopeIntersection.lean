import SlopeFinite

/-! # A pencil of embeddings from a two-dimensional space -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


variable {P Y : Type} [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

omit [FiniteDimensional ℂ Y] in
theorem pencil_meet {A B : P →ₗ[ℂ] Y} (d : finrank ℂ P = 2) (a : Function.Injective A)
    (u : ∀ x, x ≠ 0 → ∀ c : ℂ, B x ≠ c • A x) :
    finrank ℂ (LinearMap.range A ⊓ LinearMap.range B : Submodule ℂ Y) ≤ 1 := by
  by_contra! k
  have b : LinearMap.range A ≤ LinearMap.range B :=
    inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left
      (by rw [LinearMap.finrank_range_of_inj a,d];exact k))
  have e : LinearMap.range A = LinearMap.range B := Submodule.eq_of_le_of_finrank_le b
    (by rw [LinearMap.finrank_range_of_inj a];exact LinearMap.finrank_range_le _)
  let C := B.codRestrict (LinearMap.range A) fun x => e.ge ⟨x,rfl⟩
  rcases singular_member A.rangeRestrict C (by omega) (LinearMap.finrank_range_le _) with
    ⟨x,n,j⟩|⟨c,x,n,j⟩
  · exact n (a ((show A x = 0 from congrArg Subtype.val j).trans (map_zero A).symm))
  exact u x n c (congrArg Subtype.val j)

theorem triple_zero {A B C : P →ₗ[ℂ] Y} (d : finrank ℂ P = 2) (a : Function.Injective A)
    (u : ∀ x, x ≠ 0 → ∀ c : ℂ, B x ≠ c • A x)
    {s t : ℂ} (v : s ≠ 0) (w : t ≠ 0) (f : ∀ x, C x = s • A x + t • B x)
    {y : Y} (p : y ∈ LinearMap.range A) (q : y ∈ LinearMap.range B)
    (l : y ∈ LinearMap.range C) : y = 0 := by
  obtain ⟨x,rfl⟩ := l
  by_contra z
  have n : x ≠ 0 := fun e => z (by rw [e,map_zero])
  have i : A x ∈ LinearMap.range A ⊓ LinearMap.range B := by
    refine ⟨⟨_,rfl⟩,((LinearMap.range B).smul_mem_iff v).mp ?_⟩
    rw [f] at q
    exact ((LinearMap.range B).add_mem_iff_left ((LinearMap.range B).smul_mem t ⟨x,rfl⟩)).mp q
  have j : B x ∈ LinearMap.range A ⊓ LinearMap.range B := by
    refine ⟨((LinearMap.range A).smul_mem_iff w).mp ?_,⟨_,rfl⟩⟩
    rw [f] at p
    exact ((LinearMap.range A).add_mem_iff_right ((LinearMap.range A).smul_mem s ⟨x,rfl⟩)).mp p
  obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp (Seven.line_comparison
    (pencil_meet d a u) i (fun k => n (a (k.trans (map_zero A).symm)))
    (Submodule.mem_span_singleton_self _) j)
  exact u x n c e.symm

end Rank41.Ten

#print axioms Rank41.Ten.triple_zero
