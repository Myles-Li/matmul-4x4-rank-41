import SlcSection

/-! # The alternating quotient gives a simultaneous word lift -/

noncomputable section
namespace Rank41.Slc
open Module Matrix Rank41.Incidence Motion Extn Radial Pencil Twv

variable {n : ℕ} {r : Radial n}

namespace Family
variable (f : Family r)

theorem zero_right (a b c : V) :
    test r.F r.i r.j c a (f.A b c) = 0 := (f.section_mem b c).2 a

theorem zero_left (a b c : V) :
    test r.F r.i r.j b a (f.A b c) = 0 := by
  rw [f.alt,map_neg,f.zero_right,neg_zero]

theorem cycle (a b c d : V) :
    test r.F r.i r.j b a (f.A c d) = test r.F r.i r.j c a (f.A d b) := by
  have t := switch (⟨_,f.section_mem d⟩ : sys r) a b c
  change test r.F r.i r.j b a (f.A d c) + test r.F r.i r.j c a (f.A d b) = 0 at t
  rw [f.alt d c,map_neg,neg_add_eq_zero] at t
  exact t

end Family

namespace Section
variable (s : Section r)

def theta : V →ₗ[ℂ] contents r :=
  (dotLeft s.b).smulRight (s.f.A s.c r.y) + (dotLeft s.c).smulRight (s.f.A r.y s.b) +
    (dotLeft r.y).smulRight (s.f.A s.b s.c)

theorem theta_eq (q : V) :
    s.theta q = (s.b ⬝ᵥ q) • s.f.A s.c r.y + (s.c ⬝ᵥ q) • s.f.A r.y s.b +
      (r.y ⬝ᵥ q) • s.f.A s.b s.c := rfl

def word : V →ₗ[ℂ] Words n := (LinearMap.fst ℂ _ _).comp s.theta

theorem word_active (q : V) : active r.i r.j (s.word q) := by
  have a (b c) := (s.f.section_mem b c).1
  change active _ _ (s.theta q).1
  rw [s.theta_eq]
  simp [active,(a _ _).1,(a _ _).2]

def E : V →ₗ[ℂ] quotient r.F r.i r.j :=
  (error r.F r.i r.j (s.f.A s.c r.y)).comp (colOuter s.b)

theorem E_eq (a : V) : s.E a = test r.F r.i r.j s.b a (s.f.A s.c r.y) := rfl

theorem error_on {M : Mat4} (m : M ∈ s.L) (q : V) :
    error r.F r.i r.j (s.theta q) M = s.E (M *ᵥ q) := by
  obtain ⟨a,d,e,k⟩ := s.decompose m
  rw [k,map_add,map_add,add_mulVec,add_mulVec,outer_apply,outer_apply,outer_apply,
    map_add,map_add,map_smul,map_smul,map_smul]
  change test r.F r.i r.j s.b a (s.theta q) + test r.F r.i r.j s.c d (s.theta q) +
    test r.F r.i r.j r.y e (s.theta q) = _
  simp only [theta_eq,map_add,map_smul,s.f.zero_left,s.f.zero_right,smul_zero,
    add_zero,zero_add,E_eq]
  rw [s.f.cycle d s.b s.c r.y,s.f.cycle e s.b s.c r.y,s.f.cycle e s.c r.y s.b]

def lift : V →ₗ[ℂ] Words n :=
  ((project r.F r.i r.j).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))).choose.comp s.E

theorem lift_eq (a : V) : project r.F r.i r.j (s.lift a) = s.E a :=
  LinearMap.congr_fun ((project r.F r.i r.j).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))).choose_spec (s.E a)

def residual (q : V) : Mat4 →ₗ[ℂ] Words n := act r.F (s.word q) - s.lift.comp (atCol q)

def H (q : V) : Mat4 →ₗ[ℂ] Mat4 :=
  ((record r.F r.i r.j).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (record_inj r))).choose.comp (s.residual q)

theorem first {M : Mat4} (m : M ∈ s.L) (q : V) :
    Twv.diag r.F M (s.word q) = record r.F r.i r.j (s.H q M) + s.lift (M *ᵥ q) := by
  have eq : project r.F r.i r.j (s.residual q M) = 0 := by
    have e := s.error_on m q
    obtain ⟨⟨i,j⟩,_⟩ := (space_mem _).mp m
    rw [error_eq,i,j,zero_smul,zero_smul,sub_zero,sub_zero] at e
    rw [residual,LinearMap.sub_apply,LinearMap.comp_apply,act_eq,map_sub,s.lift_eq,
      atCol_apply,sub_eq_zero]
    exact e
  obtain ⟨B,e⟩ := (Submodule.Quotient.mk_eq_zero _).mp eq
  have k : s.H q M = B := by
    rw [H,LinearMap.comp_apply,← e]
    exact LinearMap.congr_fun ((record r.F r.i r.j).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (record_inj r))).choose_spec B
  rw [k,e,residual,LinearMap.sub_apply,LinearMap.comp_apply,atCol_apply,act_eq,sub_add_cancel]

theorem balance {M N : Mat4} (m : M ∈ s.L) (l : N ∈ s.L) (q : V) :
    M * s.H q N + raw r.F M (s.lift (N *ᵥ q)) =
      N * s.H q M + raw r.F N (s.lift (M *ᵥ q)) := by
  have a := commute r.F M N (s.word q)
  rw [s.first l,s.first m,map_add,map_add,diag_record ((space_mem _).mp m).1,
    diag_record ((space_mem _).mp l).1] at a
  have h := congrArg (out r.F) a
  rw [map_add,map_add,recover _ r.correct,recover _ r.correct] at h
  exact h

end Section
end Rank41.Slc

#print axioms Rank41.Slc.Section.first
#print axioms Rank41.Slc.Section.balance
