import PlainSeparate

/-! # Only the equality case with a common null vector can survive -/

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

theorem six (d : finrank ℂ D = 4) (p : s.q = 6) (a : s.Covers)
    {e : E} (n : e ≠ 0) (i : s.Detects e) : 32 ≤ s.size := by
  have y := s.detect_y i
  have k := s.count
  by_cases w : ∃ b : D →ₗ[ℂ] ℂ, b ≠ 0 ∧ s.atRow b = ⊤
  · obtain ⟨b,m,l⟩ := w
    have r := hyperplane m
    obtain ⟨u,v,_,h⟩ := s.two_step m l
    have j := (s.cut b).partial_four (by omega) (by omega) (s.covers_cut a b) (by omega)
    omega
  obtain ⟨f,j,t⟩ := s.independent_test n i
  have z : s.line e ⊓ s.line f = ⊥ := by
    apply bot_unique
    rintro b ⟨u,v⟩
    change b = 0
    by_contra g
    have h := s.line_iff.mp u
    have m := s.small_line (fun q => w ⟨b,g,q⟩) n h
    have l := Seven.line_comparison m.le h n
      (show e ∈ Submodule.span ℂ {e} from Submodule.subset_span (Set.mem_singleton _))
    obtain ⟨c,r⟩ := Submodule.mem_span_singleton.mp (l (s.line_iff.mp v))
    exact t c r.symm
  have top : s.line e ⊔ s.line f = ⊤ := by
    have l := Submodule.finrank_sup_add_finrank_inf_eq (s.line e) (s.line f)
    rw [z,finrank_bot] at l
    have u := s.line_size e
    have v := s.line_size f
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,finrank_linearMap,finrank_self,mul_one]
    omega
  suffices h : finrank ℂ D * finrank ℂ s.W ≤ s.size by rw [d] at h;omega
  apply separate
  intro v nv
  obtain ⟨l,m,_⟩ := Submodule.exists_le_ker_of_notMem
    (show v ∉ (⊥ : Submodule ℂ D) from nv)
  obtain ⟨b,h,c,g,rfl⟩ := Submodule.mem_sup.mp (top.ge (Submodule.mem_top (x := l)))
  by_cases r : b v = 0
  · refine ⟨c,fun q => m (by rw [LinearMap.add_apply,r,q,zero_add]),?_⟩
    exact s.detect_size j (fun _ u => s.score_mixed u (s.line_iff.mp g))
  exact ⟨b,r,s.detect_size i (fun _ u => s.score_mixed u (s.line_iff.mp h))⟩

theorem limit (d : finrank ℂ D = 4) (k : finrank ℂ s.W ≤ 8)
    {e : E} (n : e ≠ 0) (i : s.Detects e) (u : s.size + finrank ℂ s.W ≤ 38) :
    s.size = 30 ∧ finrank ℂ s.W = 8 ∧ ∃ v : D, v ≠ 0 ∧ ∀ x, s.R x v = 0 := by
  have y := s.detect_y i
  have a := s.count
  have c := s.cap
  have p : s.q = 6 := by
    by_contra r
    rcases (show s.q = 7 ∨ s.q = 8 by omega) with h|h
    · have g := s.seven d h (by omega)
      omega
    have g := s.eight d h (by omega)
    omega
  have z : ¬ s.Covers := by
    intro l
    have g := s.six d p l n i
    omega
  unfold Covers at z
  push Not at z
  obtain ⟨v,m,h⟩ := z
  have g := s.six_missing d p (by omega) h m
  exact ⟨by omega,by omega,v,h,m⟩

end System

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.System.six
#print axioms Rank41.Twv.Pencil2.System.limit
