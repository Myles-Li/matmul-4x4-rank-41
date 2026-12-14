import CyclicSpectrum

/-! # One scalar projection separates every response in the sum -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}


variable {r : Radial 40} {m : Model X y}

namespace Rows
variable {ι : Type} (s : ι → Rows r m)

def spectrum : Set V := {v | eigenspace s v ≠ ⊥}

theorem finite : (spectrum s).Finite := by
  have h (v : spectrum s) (i : Fin 4) : (m.onRows.op i).HasEigenvalue (v.val i) := by
    obtain ⟨g,k,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show eigenspace s v.val ≠ ⊥
      from v.property)
    exact End.hasEigenvalue_of_hasEigenvector (x := g)
      ⟨End.mem_eigenspace_iff.mpr (LinearMap.ext (k.2 i)),n⟩
  let f : spectrum s → ∀ i, (m.onRows.op i).Eigenvalues := fun v i => ⟨_,h v i⟩
  exact Finite.of_injective f (fun a b e => Subtype.ext (funext fun i =>
    congrArg Subtype.val (congrFun e i)))

theorem separate : ∃ u : V, ∀ g ∈ total s, (∀ x, u ⬝ᵥ g x = 0) → g = 0 := by
  let : Finite ↥(spectrum s) := finite s
  let K (v : spectrum s) := ann ((eigenspace s v.val).map (LinearMap.applyₗ m.z))
  have proper (v : spectrum s) : K v ≠ ⊤ := by
    obtain ⟨g,k,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show eigenspace s v.val ≠ ⊥
      from v.property)
    obtain ⟨u,h⟩ := normalized_dot (show g m.z ≠ 0 from fun a => n (single_zero k.2 a))
    intro e
    have a : u ∈ K v := by rw [e];trivial
    have f := ann_iff.mp a (g m.z) ⟨_,k,rfl⟩
    rw [dotProduct_comm,h] at f
    exact one_ne_zero f
  obtain ⟨u,h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top K proper
  let L : Target X →ₗ[ℂ] X →ₗ[ℂ] ℂ := (LinearMap.llcomp ℂ X V ℂ) (dotLeft u)
  let D := total s ⊓ LinearMap.ker L
  have k : m.onRows.Invariant D := by
    intro i g a
    refine ⟨stable s i _ a.1,LinearMap.mem_ker.mpr ?_⟩
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp a.2) (m.action.op i x)
  have z : D = ⊥ := by
    by_contra p
    obtain ⟨v,g,a,n,e⟩ := m.onRows.eigen k p
    have b : g ∈ eigenspace s v := ⟨a.1,fun i x => LinearMap.congr_fun (e i) x⟩
    have f : v ∈ spectrum s := by
      intro l
      rw [show eigenspace s v = ⊥ from l,Submodule.mem_bot] at b
      exact n b
    apply h ⟨v,f⟩
    apply ann_iff.mpr
    rintro _ ⟨j,c,rfl⟩
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp (line_comparison (unique_line s v)
      b n (show g ∈ LinearMap.ker L from a.2) c)) m.z
  refine ⟨u,fun g a l => ?_⟩
  have e : g ∈ D := ⟨a,LinearMap.mem_ker.mpr (LinearMap.ext l)⟩
  rwa [z,Submodule.mem_bot] at e

end Rows

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Rows.separate
