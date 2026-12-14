import OrbitRestriction

/-! # A common scalar projection from a cyclic test family -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {D U X : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}


variable {p : Motion D y} {q : Motion U y} {r : Radial 40} {m : Model X y}
  {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Equations
variable (w : Equations r p q)

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ U] in
theorem pullback (j : ι → D →ₗ[ℂ] Dual ℂ X) (a : ∀ i, p.Intertwines m.dual (j i))
    (n : Function.Injective (LinearMap.pi j)) {s : X →ₗ[ℂ] U} (b : m.Intertwines q s)
    {f : D →ₗ[ℂ] firstSlot r} (h : f ∈ p.solutions (firstSlot r)) :
    (w.response f).comp s ∈ Rows.total (fun u : Rows r m => u) := by
  obtain ⟨g,l,e⟩ := Motion.decompose w.full j a n h
  change (s.lcomp ℂ V) (w.response f) ∈ _
  rw [e,map_sum,map_sum]
  apply Submodule.sum_mem
  intro i _
  exact Rows.member (fun u : Rows r m => u) (w.restrict (m := m) (a i) b) ⟨g i,l i,rfl⟩

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ U] in
theorem scalar_test (j : ι → D →ₗ[ℂ] Dual ℂ X) (a : ∀ i, p.Intertwines m.dual (j i))
    (n : Function.Injective (LinearMap.pi j))
    (all : ∀ x : U, ∃ s : X →ₗ[ℂ] U, m.Intertwines q s ∧ s m.z = x) :
    ∃ u : V, ∀ f ∈ p.solutions (firstSlot r), (∀ x, u ⬝ᵥ w.response f x = 0) → w.response f = 0 := by
  obtain ⟨u,h⟩ := Rows.separate (fun t : Rows r m => t)
  refine ⟨u,fun f k z => LinearMap.ext fun x => ?_⟩
  obtain ⟨s,b,rfl⟩ := all x
  exact LinearMap.congr_fun (h _ (w.pullback (m := m) j a n b k) (fun v => z (s v))) m.z

end Equations

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Equations.scalar_test
