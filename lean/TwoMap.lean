import InvertibleFrame

/-! # Pointwise dependence of two linear maps -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


structure Tests (u v d e : V) : Prop where
  ad : d ⬝ᵥ u = 1
  nd : d ⬝ᵥ v = 0
  ae : e ⬝ᵥ u = 0
  ne : e ⬝ᵥ v = 1

theorem tests {u v : V} (hu : u ≠ 0) (hv : v ∉ Submodule.span ℂ {u}) :
    ∃ d e, Tests u v d e := by
  obtain ⟨e,a,b⟩ := independent_test hv
  obtain ⟨f,r⟩ := normalized_dot hu
  refine ⟨f - (f ⬝ᵥ v) • e,e,?_,?_,a,b⟩
  · rw [sub_dotProduct,smul_dotProduct,a,smul_zero,sub_zero,dotProduct_comm,r]
  · rw [sub_dotProduct,smul_dotProduct,b,smul_eq_mul,mul_one,sub_self]

variable {X : Type} [AddCommGroup X] [Module ℂ X] (f g : X →ₗ[ℂ] V)

theorem pointwise (dep : ∀ x, f x ≠ 0 → g x ∈ Submodule.span ℂ {f x})
    (z : ∀ x, f x = 0 → g x = 0) :
    ∃ c : ℂ, ∀ x, g x = c • f x := by
  by_cases h : ∀ x, f x = 0
  · exact ⟨0,fun x => by rw [zero_smul,z x (h x)]⟩
  push Not at h
  obtain ⟨u,hu⟩ := h
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (dep u hu)
  refine ⟨a,?_⟩
  intro v
  by_cases q : f v ∈ Submodule.span ℂ {f u}
  · obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp q
    have t := z (v - c • u) (by rw [map_sub,map_smul,hc,sub_self])
    rw [map_sub,map_smul,← ha,smul_comm c a,hc,sub_eq_zero] at t
    exact t
  obtain ⟨d,e,r⟩ := tests hu q
  have nv : f v ≠ 0 := fun t => q (t.symm ▸ Submodule.zero_mem _)
  have np : f (u + v) ≠ 0 := by
    intro j
    have t := congrArg (fun w => d ⬝ᵥ w) j
    simp [dotProduct_add,r.ad,r.nd] at t
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (dep v nv)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (dep (u+v) np)
  rw [map_add,map_add,← ha,← hb] at hc
  have ca := congrArg (fun w => d ⬝ᵥ w) hc
  have cb := congrArg (fun w => e ⬝ᵥ w) hc
  simp [dotProduct_smul,dotProduct_add,r.ad,r.nd] at ca
  simp [dotProduct_smul,dotProduct_add,r.ae,r.ne] at cb
  rw [← hb,← ca,cb]

theorem independent (z : ∀ x, f x = 0 → g x = 0)
    (ns : ∀ c : ℂ, ¬ ∀ x, g x = c • f x) : ∃ x d e, Tests (f x) (g x) d e := by
  by_contra h
  obtain ⟨c,hc⟩ := pointwise f g (by
    intro x hx
    by_contra n
    exact h ⟨x,tests hx n⟩) z
  exact ns c hc

theorem independent_high (r : 2 ≤ rk f)
    (ns : ∀ c : ℂ, ¬ ∀ x, g x = c • f x) : ∃ x d e, Tests (f x) (g x) d e := by
  by_contra h
  have dep (x) (hx : f x ≠ 0) : g x ∈ Submodule.span ℂ {f x} := by
    by_contra n
    exact h ⟨x,tests hx n⟩
  obtain ⟨c,hc⟩ := pointwise f g dep (by
    intro x hx
    by_contra n
    have q : LinearMap.range f ≤ Submodule.span ℂ {g x} := by
      rintro _ ⟨v,rfl⟩
      by_cases nv : f v = 0
      · rw [nv]; exact Submodule.zero_mem _
      have hv : f (x+v) = f v := by rw [map_add,hx,zero_add]
      have p := dep (x+v) (hv ▸ nv)
      rw [hv,map_add] at p
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp
        ((Submodule.add_mem_iff_left _ (dep v nv)).mp p)
      have na : a ≠ 0 := by rintro rfl; rw [zero_smul] at ha; exact n ha.symm
      exact Submodule.mem_span_singleton.mpr ⟨a⁻¹,by rw [← ha,inv_smul_smul₀ na]⟩
    have t := Submodule.finrank_mono q
    rw [finrank_span_singleton n] at t
    exact Nat.not_le_of_lt r t)
  exact ns c hc

end Rank41.Pencil

#print axioms Rank41.Pencil.independent
#print axioms Rank41.Pencil.independent_high
