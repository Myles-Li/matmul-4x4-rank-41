import PlainShort

/-! # Partial row spaces of ranks four and seven -/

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

omit [FiniteDimensional ℂ X] in
theorem two_step (n : b ≠ 0) (l : s.atRow b = ⊤) :
    (s.cut b).q + 2 = s.q ∧
    (s.cut b).size + finrank ℂ s.Y ≤ s.size ∧
    (s.cut b).size + finrank ℂ (s.cut b).Y ≤ s.size + 1 ∧
    finrank ℂ s.Y ≤ finrank ℂ (s.cut b).Y := by
  have h := s.cut_rank n
  rw [s.row_two l] at h
  have k := s.cut_size n
  have u := Submodule.finrank_mono (s.score_full l)
  have j := s.score_two n l
  exact ⟨h,by omega,by omega,Submodule.finrank_mono (s.more b)⟩

theorem partial_four (d : finrank ℂ D = 3) (p : s.q = 4) (a : s.Covers)
    (y : 8 ≤ finrank ℂ s.Y) : 26 ≤ s.size := by
  let : Nontrivial E := finrank_pos_iff.mp (show 0 < finrank ℂ E by rw [s.two];decide)
  obtain ⟨e,ne⟩ := exists_ne (0 : E)
  have h := s.line_size e
  obtain ⟨b,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show s.line e ≠ ⊥ by intro k; rw [k,finrank_bot] at h;omega)
  have w := hyperplane n
  by_cases l : s.atRow b = ⊤
  · obtain ⟨k,g,_⟩ := s.two_step n l
    have u := (s.cut b).two_rows (by omega) (by omega) (s.covers_cut a b)
    omega
  obtain ⟨k,g⟩ := s.one_step n (s.small_line l ne (s.line_iff.mp m))
  have u := (s.cut b).three (by omega) (by omega)
  omega

theorem seven (d : finrank ℂ D = 4) (p : s.q = 7) (y : 7 ≤ finrank ℂ s.Y) :
    33 ≤ s.size := by
  obtain ⟨b,n,l⟩ := s.full_direction (by omega)
  have h := hyperplane n
  obtain ⟨k,u,_,v⟩ := s.two_step n l
  obtain ⟨c,m,j⟩ := (s.cut b).full_direction (by omega)
  have g := hyperplane m
  obtain ⟨q,w,_⟩ := (s.cut b).two_step m j
  have f := ((s.cut b).cut c).three (by omega) (by omega)
  omega

end System

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.System.partial_four
#print axioms Rank41.Twv.Pencil2.System.seven
