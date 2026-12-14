import NineMatch

/-! # A scalar ratio on the entire four-dimensional kernel -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


open Motion
namespace Comparison
variable {A B : T →ₗ[ℂ] Words 40} {τ : T →ₗ[ℂ] V}

def Relation (A B : T →ₗ[ℂ] Words 40) (τ : T →ₗ[ℂ] V) :=
  ∀ {x y z a}, A x = B y → A z = B a → ∀ i : Fin 4,
    τ x i • A a + τ a i • A x = τ z i • A y + τ y i • A z

theorem vanishes (p : Relation A B τ) (l : 5 ≤ rk A) (n : 5 ≤ finrank ℂ (overlaps A B))
    {i : Fin 4} {x y : T} (h : A x = B y) (z : τ y i = 0) : τ x i = 0 := by
  by_contra k
  have inc : (sectionOf A B τ i).map A ≤ Submodule.span ℂ {A y} := by
    rintro _ ⟨a,m,rfl⟩
    obtain ⟨b,e⟩ := match_iff.mp m.1
    have f := p h e i
    rw [z,show τ a i = 0 from m.2,zero_smul,add_zero,zero_smul,add_zero] at f
    exact Submodule.mem_span_singleton.mpr ⟨(τ x i)⁻¹ * τ b i,by
      rw [← smul_smul,← f,inv_smul_smul₀ k]⟩
  have j : finrank ℂ (Submodule.span ℂ {A y}) ≤ 1 := by
    classical
    simpa using finrank_span_le_card (R := ℂ) ({A y} : Set (Words 40))
  exact (by decide : ¬3 ≤ 1) ((spread l n τ i).trans ((Submodule.finrank_mono inc).trans j))

theorem ratio (p : Relation A B τ) (l : 5 ≤ rk A) (n : 5 ≤ finrank ℂ (overlaps A B))
    (d : finrank ℂ (LinearMap.ker τ) = 4) (q : ∀ c : ℂ, ∀ a, B a = c • A a → τ a = 0) :
    ∃ c : ℂ, ∀ a ∈ LinearMap.ker τ, B a = c • A a := by
  have o : ¬ overlaps A B ≤ LinearMap.ker τ := fun h =>
    (by decide : ¬5 ≤ 4) (n.trans ((Submodule.finrank_mono h).trans d.le))
  obtain ⟨y,h,t⟩ := SetLike.not_le_iff_exists.mp o
  obtain ⟨x,e⟩ := match_iff.mp h
  obtain ⟨i,k⟩ := Function.ne_iff.mp (show τ y ≠ 0 from t)
  change τ y i ≠ 0 at k
  let c := (τ y i)⁻¹ * τ x i
  have j (a) (m : a ∈ sectionOf A B τ i) : B a = c • A a := by
    obtain ⟨b,f⟩ := match_iff.mp m.1
    have v := p e f i
    have w : τ a i = 0 := m.2
    rw [w,vanishes p l n f w,zero_smul,add_zero,zero_smul,zero_add,f] at v
    unfold c
    rw [← smul_smul,v,inv_smul_smul₀ k]
  have eq : sectionOf A B τ i = LinearMap.ker τ :=
    Submodule.eq_of_le_of_finrank_le (fun a m => q c a (j a m)) (d.le.trans (wide n τ i))
  exact ⟨c,fun a m => j a (eq.ge m)⟩

end Comparison

end Rank41.Nine

#print axioms Rank41.Nine.Comparison.ratio
