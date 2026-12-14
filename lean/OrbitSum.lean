import OrbitExtension

/-! # Decomposition into solutions pulled back from a fixed module -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {D U X : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}


namespace Motion
variable {L : Submodule ℂ Mat4} {p : Motion D y} (q : Motion U y)

def power (ι : Type) : Motion (ι → U) y where
  T :=
    { toFun a := LinearMap.pi fun i => (q.T a).comp (LinearMap.proj i)
      map_add' := by
        intro a b
        refine LinearMap.ext fun x => funext fun i => ?_
        exact LinearMap.congr_fun (map_add q.T a b) (x i)
      map_smul' := by
        intro c a
        refine LinearMap.ext fun x => funext fun i => ?_
        exact LinearMap.congr_fun (map_smul q.T c a) (x i) }
  unit x := funext fun i => q.unit (x i)
  comm a b x := funext fun i => q.comm a b (x i)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℂ U] [Fintype ι] in
theorem entry (i : ι) : q.Intertwines (q.power ι) (LinearMap.single ℂ (fun _ => U) i) := by
  intro k x
  funext j
  change (Pi.single i (q.action.op k x) : ι → U) j = q.action.op k ((Pi.single i x : ι → U) j)
  by_cases e : j = i <;> simp [e]

variable {q}

omit [FiniteDimensional ℂ D] in
theorem decompose (full : Seven.Model.FullColumn L) (j : ι → D →ₗ[ℂ] U)
    (a : ∀ i, p.Intertwines q (j i)) (n : Function.Injective (LinearMap.pi j))
    {f : D →ₗ[ℂ] L} (h : f ∈ p.solutions L) :
    ∃ g : ι → U →ₗ[ℂ] L, (∀ i, g i ∈ q.solutions L) ∧ f = ∑ i, (g i).comp (j i) := by
  have c : p.Intertwines (q.power ι) (LinearMap.pi j) :=
    fun k x => funext fun i => a i k x
  obtain ⟨g,l,rfl⟩ := lift full c n h
  let e (i : ι) : U →ₗ[ℂ] ι → U := LinearMap.single ℂ (fun _ => U) i
  refine ⟨fun i => g.comp (e i),fun i => pull (q.entry i) l,?_⟩
  apply LinearMap.ext
  intro x
  have t : ∑ i, e i (j i x) = LinearMap.pi j x := by
    funext k
    simp [e,Finset.sum_apply,Pi.single_apply]
  rw [LinearMap.comp_apply,← t,map_sum,LinearMap.sum_apply]
  rfl

end Motion

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Motion.decompose
