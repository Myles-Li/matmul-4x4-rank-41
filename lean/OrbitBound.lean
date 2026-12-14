import OrbitPullback

/-! # The general dimension bound for the row equations -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {D U X : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}


variable {p : Motion D y} {q : Motion U y} {r : Radial 40}

namespace Equations
variable (w : Equations r p q)

theorem separates :
    ∃ u : V, ∀ f ∈ p.solutions (firstSlot r), (∀ x, u ⬝ᵥ w.response f x = 0) → w.response f = 0 := by
  let e := (Module.finBasis ℂ D).equivFun
  let l (i : Fin (finrank ℂ D)) := (LinearMap.proj i).comp e.toLinearMap
  let j (i : Fin (finrank ℂ D)) := p.test q (l i)
  have n : Function.Injective (LinearMap.pi j) := by
    intro x z h
    apply e.injective
    funext i
    exact LinearMap.congr_fun (congrFun h i) (p.regular q).z
  exact w.scalar_test (m := p.regular q) j (fun i => p.test_equivariant q (l i)) n
    (fun x => ⟨p.sample q x,p.sample_equivariant q x,rfl⟩)

theorem upper :
    finrank ℂ ((p.solutions (firstSlot r)).map w.response) ≤ finrank ℂ U := by
  obtain ⟨u,h⟩ := w.separates
  let L : (U →ₗ[ℂ] V) →ₗ[ℂ] U →ₗ[ℂ] ℂ := LinearMap.compRight ℂ (dotLeft u)
  let S := (p.solutions (firstSlot r)).map w.response
  have k : S ⊓ LinearMap.ker L = ⊥ := by
    apply bot_unique
    rintro _ ⟨⟨f,a,rfl⟩,b⟩
    exact h f a fun x => LinearMap.congr_fun (LinearMap.mem_ker.mp b) x
  have e := balance S L
  rw [k,finrank_bot,add_zero] at e
  change finrank ℂ S ≤ _
  rw [← e]
  exact (Submodule.finrank_le _).trans (by rw [finrank_linearMap,finrank_self,mul_one])

end Equations

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Equations.upper
