import CyclicSeparation

/-! # Extending solutions across an injective intertwining map -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {D U X : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}


namespace Motion
variable {L : Submodule ℂ Mat4} {p : Motion D y} {q : Motion U y}

def Intertwines (p : Motion D y) (q : Motion U y) (j : D →ₗ[ℂ] U) :=
  ∀ i x, j (p.action.op i x) = q.action.op i (j x)

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ U] in
theorem pull_eval {j : D →ₗ[ℂ] U} (a : p.Intertwines q j) (f : U →ₗ[ℂ] L) (x : D) :
    p.evaluation L (f.comp j) x = q.evaluation L f (j x) := by
  rw [p.evaluation_at,q.evaluation_at]
  exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.comp_apply,a i]

omit [FiniteDimensional ℂ D] [FiniteDimensional ℂ U] in
theorem pull {j : D →ₗ[ℂ] U} (a : p.Intertwines q j)
    {f : U →ₗ[ℂ] L} (h : f ∈ q.solutions L) : f.comp j ∈ p.solutions L := by
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro x
  rw [pull_eval a,LinearMap.mem_ker.mp h];rfl

omit [FiniteDimensional ℂ D] in
theorem lift (full : Seven.Model.FullColumn L) {j : D →ₗ[ℂ] U} (a : p.Intertwines q j)
    (n : Function.Injective j) {f : D →ₗ[ℂ] L} (h : f ∈ p.solutions L) :
    ∃ g ∈ q.solutions L, f = g.comp j := by
  obtain ⟨u,e⟩ := Extn.factor_ker j f (fun x hx => by rw [n (hx.trans (map_zero j).symm),map_zero])
  have d : f = u.comp j := LinearMap.ext e
  have s : q.action.Invariant (LinearMap.range j) := by
    rintro i _ ⟨x,rfl⟩
    exact ⟨_,a i x⟩
  obtain ⟨g,k,b⟩ := q.extend_solution full 0 _ s u (by
    rintro _ ⟨x,rfl⟩
    rw [← pull_eval a,← d,LinearMap.mem_ker.mp h];rfl)
  exact ⟨g,k,LinearMap.ext fun x => (e x).trans (b (j x) ⟨_,rfl⟩).symm⟩

end Motion

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Motion.lift
#print axioms Rank41.Cyclic.Motion.pull
