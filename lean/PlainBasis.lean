import PlainDirection

/-! # Basis decompositions of the physical directions -/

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

theorem split_map {ι : Type} [Fintype ι] (a : Module.Basis ι ℂ D) (f : D →ₗ[ℂ] E) :
    (∑ i, strip (a.coord i) (f (a i))) = f := by
  apply LinearMap.ext
  intro v
  rw [LinearMap.sum_apply]
  have h := congrArg f (a.sum_repr v)
  rw [map_sum] at h
  simp_rw [map_smul] at h
  exact h

theorem coord_ne {ι : Type} (a : Module.Basis ι ℂ D) (i : ι) : a.coord i ≠ 0 := by
  intro h
  have l := LinearMap.congr_fun h (a i)
  simp at l

def Covers := ∀ v : D, (∀ x, s.R x v = 0) → v = 0

theorem covers_cut (a : s.Covers) (b : D →ₗ[ℂ] ℂ) : (s.cut b).Covers :=
  fun v h => Subtype.ext (a v.val h)

variable [FiniteDimensional ℂ D] [FiniteDimensional ℂ E]

theorem positive (a : s.Covers) (d : 0 < finrank ℂ D) : 0 < s.q := by
  let : Nontrivial D := finrank_pos_iff.mp d
  obtain ⟨v,h⟩ := exists_ne (0 : D)
  have e : LinearMap.range s.R ≠ ⊥ := by
    intro z
    exact h (a v fun x => LinearMap.congr_fun (show s.R x = 0 from z.le ⟨x,rfl⟩) v)
  exact Nat.pos_of_ne_zero fun z => e (Submodule.finrank_eq_zero.mp z)

theorem surj (l : s.q = finrank ℂ D * 2) : Function.Surjective s.R := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_linearMap,s.two]
  exact l

theorem nonfull (l : s.q < finrank ℂ D * 2) :
    ∃ b : D →ₗ[ℂ] ℂ, b ≠ 0 ∧ s.atRow b ≠ ⊤ := by
  by_contra! k
  have t : LinearMap.range s.R = ⊤ := by
    apply top_unique
    intro f _
    let a := finBasis ℂ D
    rw [← split_map a f]
    exact Submodule.sum_mem _ fun i _ =>
      show f (a i) ∈ s.atRow (a.coord i) from (k _ (coord_ne _ _)).ge Submodule.mem_top
  unfold q at l
  rw [t,finrank_top,finrank_linearMap,s.two] at l
  exact lt_irrefl _ l

theorem cap : s.q ≤ finrank ℂ D * 2 := by
  have h := (LinearMap.range s.R).finrank_le
  rwa [finrank_linearMap,s.two] at h

theorem row_top (l : s.q = finrank ℂ D * 2) (b : D →ₗ[ℂ] ℂ) : s.atRow b = ⊤ :=
  top_unique fun e _ => s.surj l (strip b e)

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ E] in
theorem row_two (l : s.atRow b = ⊤) : finrank ℂ (s.atRow b) = 2 := by
  rw [l,finrank_top,s.two]

end System

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.System.surj
#print axioms Rank41.Twv.Pencil2.System.nonfull
