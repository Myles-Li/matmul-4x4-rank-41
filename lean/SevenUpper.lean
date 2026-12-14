import SevenFibers

/-! # The eight-dimensional upper bound for the row equations -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y} {v : V}

namespace Rows
variable (w : Rows r m)

theorem separate_fibers : ∃ u : V, ∀ v, ∀ g ∈ w.fiber v, u ⬝ᵥ g m.z = 0 → g = 0 := by
  let : Finite ↥w.weights := w.finite_weights
  let K (v : w.weights) := ann (w.output v.val)
  have l (v : w.weights) : K v ≠ ⊤ := by
    intro k
    have d := ann_dim (w.output v.val)
    rw [w.output_dim,show ann (w.output v.val) = ⊤ from k,finrank_top,dimV] at d
    have h := positive_sub (show w.fiber v.val ≠ ⊥ from v.property)
    omega
  obtain ⟨u,h⟩ := Submodule.exists_forall_notMem_of_forall_ne_top K l
  refine ⟨u,?_⟩
  intro v g p e
  by_contra n
  have j : v ∈ w.weights := by
    intro k
    rw [show w.fiber v = ⊥ from k,Submodule.mem_bot] at p
    exact n p
  apply h ⟨v,j⟩
  apply ann_iff.mpr
  rintro _ ⟨t,a,rfl⟩
  have c : w.fiber v ≤ LinearMap.ker ((dotLeft u).comp (LinearMap.applyₗ m.z)) :=
    line_comparison (w.fiber_rank v) p n e
  exact c a

theorem upper : finrank ℂ w.image ≤ 8 := by
  obtain ⟨u,t⟩ := w.separate_fibers
  let L : Target →ₗ[ℂ] X →ₗ[ℂ] ℂ := (LinearMap.llcomp ℂ X V ℂ) (dotLeft u)
  let D := w.image ⊓ LinearMap.ker L
  have k : m.onRows.Invariant D := by
    intro i g h
    refine ⟨w.closed i _ h.1,LinearMap.mem_ker.mpr ?_⟩
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp h.2) (m.action.op i x)
  have z : D = ⊥ := by
    by_contra p
    obtain ⟨v,g,a,n,e⟩ := m.onRows.eigen k p
    exact n (t v g ⟨a.1,fun i x => LinearMap.congr_fun (e i) x⟩
      (LinearMap.congr_fun (LinearMap.mem_ker.mp a.2) m.z))
  have b := balance w.image L
  rw [show w.image ⊓ LinearMap.ker L = ⊥ from z,finrank_bot,add_zero] at b
  rw [← b]
  exact (Submodule.finrank_le _).trans (by rw [finrank_linearMap,dimX,finrank_self,mul_one])

end Rows

end Rank41.Seven

#print axioms Rank41.Seven.Rows.upper
