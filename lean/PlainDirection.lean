import PlainScore

/-! # Directions available in the row space -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

namespace Pencil2
variable {X E Z D : Type}
    [AddCommGroup X] [Module ℂ X]
    [AddCommGroup E] [Module ℂ E]
    [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup D] [Module ℂ D]

namespace System
variable (s : System X E Z D) {b : D →ₗ[ℂ] ℂ}



def traceLine : (D →ₗ[ℂ] ℂ) →ₗ[ℂ] E →ₗ[ℂ] ((D →ₗ[ℂ] E) ⧸ LinearMap.range s.R) where
  toFun b := (LinearMap.range s.R).mkQ.comp (strip b)
  map_add' a b := LinearMap.ext fun e => by
    change (LinearMap.range s.R).mkQ (strip (a+b) e) =
      (LinearMap.range s.R).mkQ (strip a e) + (LinearMap.range s.R).mkQ (strip b e)
    rw [← map_add]
    exact congrArg _ (LinearMap.ext fun x => add_smul (a x) (b x) e)
  map_smul' c b := LinearMap.ext fun e => by
    change (LinearMap.range s.R).mkQ (strip (c • b) e) =
      c • (LinearMap.range s.R).mkQ (strip b e)
    rw [← map_smul]
    exact congrArg _ (LinearMap.ext fun x => mul_smul c (b x) e)

theorem trace_iff {e : E} : s.traceLine b e = 0 ↔ e ∈ s.atRow b :=
  Submodule.Quotient.mk_eq_zero _

def line (e : E) := LinearMap.ker (s.traceLine.flip e)

theorem line_iff {e : E} : b ∈ s.line e ↔ e ∈ s.atRow b := s.trace_iff

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ D]

theorem room :
    finrank ℂ ((D →ₗ[ℂ] E) ⧸ LinearMap.range s.R) + s.q = finrank ℂ D * 2 := by
  have k := (LinearMap.range s.R).finrank_quotient_add_finrank
  rwa [finrank_linearMap,s.two] at k

theorem line_size (e : E) : s.q ≤ finrank ℂ D + finrank ℂ (s.line e) := by
  have h : LinearMap.ker (s.traceLine.flip e) = s.line e := rfl
  have a := (s.traceLine.flip e).finrank_range_add_finrank_ker
  rw [h,finrank_linearMap,finrank_self,mul_one] at a
  have t := (LinearMap.range (s.traceLine.flip e)).finrank_le
  have v := s.room
  omega

theorem full_direction (l : 3 * finrank ℂ D < 2 * s.q) :
    ∃ b : D →ₗ[ℂ] ℂ, b ≠ 0 ∧ s.atRow b = ⊤ := by
  have a := s.traceLine.finrank_range_add_finrank_ker
  rw [finrank_linearMap,finrank_self,mul_one] at a
  have t := (LinearMap.range s.traceLine).finrank_le
  rw [finrank_linearMap,s.two] at t
  have v := s.room
  obtain ⟨b,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show LinearMap.ker s.traceLine ≠ ⊥ by intro k;rw [k,finrank_bot] at a; omega)
  exact ⟨b,n,top_unique fun e _ => s.trace_iff.mp (LinearMap.congr_fun
    (LinearMap.mem_ker.mp m) e)⟩

omit [FiniteDimensional ℂ D] in
theorem small_line (up : s.atRow b ≠ ⊤) {e : E} (n : e ≠ 0) (m : e ∈ s.atRow b) :
    finrank ℂ (s.atRow b) = 1 := by
  have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr up)
  rw [finrank_top,s.two] at h
  have k := Submodule.finrank_mono (show Submodule.span ℂ {e} ≤ s.atRow b from
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr m))
  rw [finrank_span_singleton n] at k
  omega

end System

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.System.line_size
#print axioms Rank41.Twv.Pencil2.System.full_direction
