import LinkTraces

/-! # The two functionals generate the whole dual under shifts -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t} (m : Model d)


namespace Model

theorem reduce_zero {x : X} (a : ∀ c, m.theta d.f (m.A c x) = 0)
    (b : ∀ c, m.theta d.j (m.A c x) = 0) : m.reduction x = 0 := by
  apply d.joint_faith d.joint (m.reduces x)
  · apply dot_tests
    intro c
    rw [signal_dot,← m.theta_shift,a]
  apply dot_tests
  intro c
  rw [signal_dot,← m.theta_shift,b]

theorem generate (D : Submodule ℂ DualX) (a : m.theta d.f ∈ D)
    (b : m.theta d.j ∈ D) (h : ∀ c, ∀ l ∈ D, l.comp (m.A c) ∈ D) : D = ⊤ := by
  have q : D.dualCoannihilator = ⊥ := by
    apply bot_unique
    intro x k
    have z := (Submodule.mem_dualCoannihilator _).mp k
    apply m.sep
    intro c
    apply LinearMap.ext
    intro v
    rw [← m.reduce_shift]
    exact m.reduce_zero (fun w => z _ (h c _ (h v _ (h w _ a))))
      (fun w => z _ (h c _ (h v _ (h w _ b))))
  have p := Subspace.finrank_add_finrank_dualCoannihilator_eq D
  rw [q,finrank_bot,add_zero] at p
  exact Submodule.eq_of_le_of_finrank_le le_top
    (by rw [finrank_top,Subspace.dual_finrank_eq,p])

theorem separate (U : Submodule ℂ X) (a : ∀ x ∈ U, m.theta d.f x = 0)
    (b : ∀ x ∈ U, m.theta d.j x = 0) (h : ∀ c, ∀ x ∈ U, m.A c x ∈ U) : U = ⊥ := by
  apply bot_unique
  intro x k
  apply m.sep
  intro c
  apply LinearMap.ext
  intro v
  rw [← m.reduce_shift]
  exact m.reduce_zero (fun w => a _ (h w _ (h v _ (h c _ k))))
    (fun w => b _ (h w _ (h v _ (h c _ k))))

end Model

end Rank41.Ten

#print axioms Rank41.Ten.Model.generate
#print axioms Rank41.Ten.Model.separate
