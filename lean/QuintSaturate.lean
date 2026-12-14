import QuintRoots

/-! # A nonzero evaluated column generates the moving part -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

namespace Pivot
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    {A : V →ₗ[ℂ] X →ₗ[ℂ] Y} {y : V} {u : X} {q : Y →ₗ[ℂ] ℂ}


theorem saturated (h : Data A y u q) {x : X} (m : A y x ≠ 0) :
    ∃ w, q (A w x) ≠ 0 := by
  by_contra! e
  have l : LinearMap.range (A.flip u) ≤ line (A y x) := by
    rintro _ ⟨w,rfl⟩
    by_cases n : A w u = 0
    · change A w u ∈ _
      rw [n];exact Submodule.zero_mem _
    exact directed h (detect h n) m (e w)
  rw [h.hit] at l
  have k := h.two.ge.trans (Submodule.finrank_mono l)
  rw [line,finrank_span_singleton m] at k
  contradiction

theorem covers (two : rk (A y) = 2) (p : ∀ z, rk (A z) ≤ 2) (s : A y u = 0)
    (e : LinearMap.range (A.flip u) = LinearMap.range (A y))
    {x : X} (m : A y x ≠ 0) (z : V) :
    LinearMap.range (A z) ≤ LinearMap.range (A y) ⊔ LinearMap.range (A.flip x) := by
  rintro _ ⟨w,rfl⟩
  by_contra n
  obtain ⟨l,t,b⟩ := Submodule.exists_le_ker_of_notMem n
  have h : Data A y u l := ⟨p,two,e,s,fun x => b (Submodule.mem_sup_left
    (show A y x ∈ LinearMap.range (A y) from ⟨_,rfl⟩)),z,
      fun g => t (LinearMap.congr_fun g w)⟩
  obtain ⟨v,k⟩ := saturated h m
  exact k (b (Submodule.mem_sup_right (show A v x ∈ LinearMap.range (A.flip x) from ⟨_,rfl⟩)))

theorem lower (h : Data A y u q) {x : X} (m : A y x ≠ 0) :
    2 ≤ rk (A.flip x) := by
  by_contra! d
  obtain ⟨w,t⟩ := saturated h m
  have b : A w x ∈ LinearMap.range (A.flip x) := ⟨_,rfl⟩
  rw [Extn.same_line _ (Nat.le_of_lt_succ d) (x := y) m] at b
  obtain ⟨c,j⟩ := Submodule.mem_span_singleton.mp b
  exact t (by rw [← j,map_smul,show q (A.flip x y) = 0 from h.vanish x,smul_zero])

end Pivot

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Pivot.covers
#print axioms Rank41.Radial.Quint.Pivot.lower
