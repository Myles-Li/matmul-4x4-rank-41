import PlainSquares

/-! # A full column can be recovered from the unused positions -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

namespace Pencil2

variable {r : Radial 40}

theorem label_off (c : r.Covered) {M : Mat4} (m : M ∈ firstSlot r) {i : Fin 40}
    (l : i ∈ r.I) : r.F.left i M = 0 :=
  c M (first_iff.mp m).1 (first_iff.mp m).2 i (r.silent i l)

theorem recovery (c : r.Covered) {v : V} (n : v ≠ 0) {w : Words 40}
    (h : ∀ s ∈ supportedOff r.I, out r.F (filterWord s w) *ᵥ v = 0)
    {M : Mat4} (m : M ∈ firstSlot r) (p : ∀ i, w i = 0 → r.F.left i M = 0) : M = 0 := by
  obtain ⟨d,e⟩ := normalized_dot n
  have hit (B : Mat4) : M *ᵥ (B *ᵥ v) = 0 := by
    let s : Words 40 := fun i => send r.F M B i / w i
    have off : s ∈ supportedOff r.I := by
      apply (off_iff _ _).mpr
      intro i l
      simp [s,label_off c m l]
    have f : filterWord s w = send r.F M B := by
      funext i
      rw [filter_eq]
      by_cases k : w i = 0
      · rw [k,mul_zero,send_apply,p i k,zero_mul]
      exact div_mul_cancel₀ _ k
    have j := h s off
    rwa [f,recover _ r.correct,← mulVec_mulVec] at j
  apply Matrix.mulVec_injective
  funext x
  rw [zero_mulVec]
  have y := hit (vecMulVec x d)
  rwa [outer_apply,dotProduct_comm d v,e,one_smul] at y

theorem recovery_cost {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (c : r.Covered) {v : V} (n : v ≠ 0) {w : Words 40}
    (h : ∀ s ∈ supportedOff r.I, out r.F (filterWord s w) *ᵥ v = 0)
    (f : Words 40 →ₗ[ℂ] Z)
    (k : ∀ s : Words 40, (∀ i, w i ≠ 0 → s i = 0) → f s = 0) :
    14 ≤ finrank ℂ (supportedOff r.I ⊓ LinearMap.ker f : Submodule ℂ (Words 40)) := by
  classical
  let a : Words 40 := fun i => if w i = 0 then 1 else 0
  let g := (filterWord a).comp ((labels r.F).domRestrict (firstSlot r))
  have j : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M z
    apply Subtype.ext
    apply recovery c n h M.property
    intro i l
    have b : a i * r.F.left i M.val = 0 := congrFun z i
    simpa [a,l] using b
  have l : LinearMap.range g ≤ supportedOff r.I ⊓ LinearMap.ker f := by
    rintro _ ⟨M,rfl⟩
    constructor
    · apply (off_iff _ _).mpr
      intro i t
      change a i * r.F.left i M.val = 0
      rw [label_off c M.property t,mul_zero]
    apply LinearMap.mem_ker.mpr
    apply k
    intro i t
    change a i * r.F.left i M.val = 0
    simp [a,t]
  have b := Submodule.finrank_mono l
  rwa [LinearMap.finrank_range_of_inj j,first_dim] at b

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.recovery_cost
