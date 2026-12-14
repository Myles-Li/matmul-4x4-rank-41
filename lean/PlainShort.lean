import PlainBinary

/-! # Lower bounds in at most two physical dimensions -/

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

variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ E] [FiniteDimensional ℂ Z]
    [FiniteDimensional ℂ D]

theorem one_step (n : b ≠ 0) (l : finrank ℂ (s.atRow b) = 1) :
    (s.cut b).q + 1 = s.q ∧ (s.cut b).size + 10 ≤ s.size + (s.cut b).q := by
  have a := s.cut_rank n
  rw [l] at a
  have u := s.score_one n l
  have v := (s.cut b).count
  have t := s.cut_size n
  exact ⟨a,by omega⟩

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z] in
theorem odd (p : s.q + 1 = finrank ℂ D * 2) :
    ∃ b : D →ₗ[ℂ] ℂ, b ≠ 0 ∧ finrank ℂ (s.atRow b) = 1 := by
  obtain ⟨b,n,m⟩ := s.nonfull (by omega)
  have l := s.cut_rank n
  have d := hyperplane n
  have w := (s.cut b).cap
  have k := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr m)
  rw [finrank_top,s.two] at k
  exact ⟨b,n,by omega⟩

theorem one (d : finrank ℂ D = 1) (p : s.q = 1) : 10 ≤ s.size := by
  obtain ⟨b,n,l⟩ := s.odd (by omega)
  obtain ⟨a,h⟩ := s.one_step n l
  omega

theorem last (d : finrank ℂ D = 1) (p : s.q = 2) : 11 ≤ s.size := by
  obtain ⟨b,n,l⟩ := s.full_direction (by omega)
  have r := s.score_two n l
  have k := s.cut_rank n
  rw [s.row_two l] at k
  have u := (s.cut b).count
  have w : (s.cut b).W = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [s.fourteen];omega)
  have z : 12 ≤ finrank ℂ (s.cut b).Y := by
    unfold Y
    rw [w]
    exact s.enough
  have t := s.cut_size n
  omega

theorem three (d : finrank ℂ D = 2) (p : s.q = 3) : 19 ≤ s.size := by
  obtain ⟨b,n,l⟩ := s.odd (by omega)
  obtain ⟨a,h⟩ := s.one_step n l
  have y := hyperplane n
  have t := (s.cut b).last (by omega) (by omega)
  omega

theorem two_rows (d : finrank ℂ D = 2) (p : s.q = 2) (a : s.Covers) : 19 ≤ s.size := by
  obtain ⟨b,n,e,v,m⟩ := binary d s.two (H := LinearMap.range s.R) p
  have h := hyperplane n
  have j := (s.cut b).positive (s.covers_cut a b) (by omega)
  have u : s.atRow b ≠ ⊤ := by
    intro l
    have k := s.cut_rank n
    rw [s.row_two l] at k
    omega
  obtain ⟨k,r⟩ := s.one_step n (s.small_line u v m)
  have w := (s.cut b).one (by omega) (by omega)
  omega

end System

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.System.three
#print axioms Rank41.Twv.Pencil2.System.two_rows
