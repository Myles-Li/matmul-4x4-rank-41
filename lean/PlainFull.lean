import PlainGrowth

/-! # Full spaces of three and four physical directions -/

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

theorem six_full (d : finrank ℂ D = 3) (p : s.q = 6) {t u : ℕ}
    (g : 3 * t < 12 + 2 * finrank ℂ s.Y) (j : 2 * u < 13 + t) :
    t + u + 11 ≤ s.size := by
  have f : s.q = finrank ℂ D * 2 := by omega
  obtain ⟨b,n,h⟩ := s.growth f (t := t) (by rw [d];omega)
  have m := hyperplane n
  obtain ⟨a,_,k,_⟩ := s.two_step n (s.row_top f b)
  have l : (s.cut b).q = finrank ℂ (LinearMap.ker b) * 2 := by omega
  have db : finrank ℂ (LinearMap.ker b) = 2 := by omega
  obtain ⟨c,z,hc⟩ := (s.cut b).growth l (t := u) (by rw [db];omega)
  have mc := hyperplane z
  obtain ⟨w,_,q,_⟩ := (s.cut b).two_step z ((s.cut b).row_top l c)
  have r := ((s.cut b).cut c).last (by omega) (by omega)
  omega

theorem eight (d : finrank ℂ D = 4) (p : s.q = 8) (y : 6 ≤ finrank ℂ s.Y) :
    33 ≤ s.size := by
  obtain ⟨b,n,l⟩ := s.full_direction (by omega)
  have m := hyperplane n
  obtain ⟨k,h,_,v⟩ := s.two_step n l
  have a := (s.cut b).six_full (t := 7) (u := 9) (by omega) (by omega)
    (by omega) (by decide)
  omega

theorem six_missing (d : finrank ℂ D = 4) (p : s.q = 6) (y : 8 ≤ finrank ℂ s.Y)
    {v : D} (n : v ≠ 0) (m : ∀ x, s.R x v = 0) : 30 ≤ s.size := by
  obtain ⟨b,t,_⟩ := Submodule.exists_le_ker_of_notMem
    (show v ∉ (⊥ : Submodule ℂ D) from n)
  have u : b ≠ 0 := by intro l;exact t (by rw [l];rfl)
  have j := hyperplane u
  have z : s.atRow b = ⊥ := by
    apply bot_unique
    intro e h
    obtain ⟨x,hx⟩ := (show strip b e ∈ LinearMap.range s.R from h)
    have f := m x
    rw [hx,strip_at] at f
    exact (smul_eq_zero.mp f).resolve_left t
  have k := s.cut_rank u
  rw [z,finrank_bot] at k
  have h := Submodule.finrank_mono (s.more b)
  have l := (s.cut b).six_full (t := 9) (u := 10) (by omega) (by omega)
    (by omega) (by decide)
  have i := s.cut_size u
  omega

end System

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.System.eight
#print axioms Rank41.Twv.Pencil2.System.six_missing
