import TenAxis

/-! # A slice cannot kill three successive terms of a chain -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

theorem pair_expansion {S : Submodule ℂ X} (s : finrank ℂ S ≤ 2)
    {x z : X} (hx : x ∈ S) (nx : x ≠ 0) (hz : z ∈ S)
    (h : z ∉ Submodule.span ℂ {x}) (u : X) (hu : u ∈ S) :
    ∃ a b : ℂ, u = a • x + b • z := by
  let U := Submodule.span ℂ {x}
  let W := U ⊔ Submodule.span ℂ {z}
  have lt : U < W := lt_of_le_of_ne le_sup_left (fun e =>
    h ((sup_eq_left.mp e.symm) (Submodule.subset_span rfl)))
  have l := Submodule.finrank_lt_finrank_of_lt lt
  rw [show finrank ℂ U = 1 from finrank_span_singleton nx] at l
  have e : W = S := Submodule.eq_of_le_of_finrank_le
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)) (s.trans l)
  rw [← e] at hu
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨a,b,rfl⟩

namespace System
variable (g : System t) {c d : V}

include g in
theorem chain (ne : ¬ Eigenline (t.A c) (t.A d)) {u : r.pairSpace} (nu : u ≠ 0)
    (b : t.A d u = 0) (b' : t.A d (t.A c u) = 0)
    (b'' : t.A d (t.A c (t.A c u)) = 0) : False := by
  have lin : t.A c u ∉ Submodule.span ℂ {u} := by
    intro h
    obtain ⟨a,e⟩ := Submodule.mem_span_singleton.mp h
    exact ne ⟨u,nu,a,0,e.symm,b.trans (zero_smul ℂ u).symm⟩
  have k := (t.A d).finrank_range_add_finrank_ker
  rw [g.dim] at k
  have p := g.slice_two ne nu b
  unfold rk at p
  have small : finrank ℂ (LinearMap.ker (t.A d)) ≤ 2 := by omega
  apply ne
  apply kernel_eigen nu b
  intro x h
  obtain ⟨a,q,rfl⟩ := pair_expansion small b nu b' lin x h
  rw [LinearMap.mem_ker,map_add,map_smul,map_smul,map_add,map_smul,map_smul,
    b',b'',smul_zero,smul_zero,add_zero]

end System

end Rank41.Ten

#print axioms Rank41.Ten.pair_expansion
#print axioms Rank41.Ten.System.chain
