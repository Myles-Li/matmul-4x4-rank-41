import PlainRecover

/-! # Equality leaves too few labels for the missing column -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

namespace Frame
open Pencil2 Coordinates

variable {r : Radial 40} (t : Frame r)

local instance (t : Frame r) : AddCommGroup t.blank :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance (t : Frame r) : AddCommGroup t.nullRows :=
  Module.addCommMonoidToAddCommGroup ℂ

variable {w : t.blank →ₗ[ℂ] Words 40}

theorem column_zero (h : ∀ T : t.blank, Carries r.F r.i r.j T.val (w T))
    {v : V} (m : ∀ M ∈ firstSlot r, t.projectionRows M v = 0) (T : t.blank) :
    ∀ s ∈ Pencil2.squares r, out r.F (filterWord s (w T)) *ᵥ v = 0 := by
  let f := (atCol v).comp ((out r.F).comp (filterWord (w T)))
  have k (s : Words 40) : f s = out r.F (filterWord s (w T)) *ᵥ v := by
    have l : filterWord (w T) s = filterWord s (w T) := funext fun _ => mul_comm _ _
    rw [← l]
    rfl
  have z : Pencil2.squares r ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨M,a,N,b,rfl⟩
    change f (productRead r.F N M) = 0
    rw [k,t.word_square (h T) a b,add_mulVec,← mulVec_mulVec,
      ← mulVec_mulVec,← t.projection_eq,← t.projection_eq,m M a,m N b,map_zero,
      LinearMap.zero_apply,mulVec_zero,mulVec_zero,add_zero]
  exact fun s a => (k s).symm.trans (LinearMap.mem_ker.mp (z a))

theorem unused (h : ∀ T : t.blank, Carries r.F r.i r.j T.val (w T))
    {v : V} (n : v ≠ 0) (m : ∀ M ∈ firstSlot r, t.projectionRows M v = 0)
    (u : Pencil2.squares r = supportedOff r.I) :
    14 ≤ finrank ℂ (supportedOff r.I ⊓ LinearMap.ker (t.packing w) : Submodule ℂ (Words 40)) := by
  obtain ⟨T,f⟩ := max_coordinate w
  have k := t.column_zero h m T
  rw [u] at k
  apply recovery_cost t.cov n k
  intro s g
  have z (x : t.blank) : filterWord s (w x) = 0 := by
    funext i
    rw [filter_eq]
    by_cases e : w T i = 0
    · rw [f i e,mul_zero];rfl
    rw [g i e,zero_mul];rfl
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro x
  change t.unfoldWords w s y x = 0
  simp [t.unfold_at,z]

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.unused
