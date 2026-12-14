import TenEvaluation

/-! # Exclusion of rank-one evaluations on the hyperplane -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Chart
variable (d : Chart t)

theorem no_sample {x : V} {s : Two} (n : x ≠ 0) (m : s ≠ 0) (y : r.y ⬝ᵥ x = 0)
    (h : sample 2 x s ∈ d.tensors) : False := by
  obtain ⟨T,l,k⟩ := (d.tensors_iff _).mp h
  have c (a : V) : d.code (T a) = (a ⬝ᵥ x) • sample 1 x s :=
    (k a).trans (sample_down 1 x s a)
  have v (a : V) (w : a ⬝ᵥ x = 0) : T a = 0 :=
    d.code_inj (((t.pool_iff _).mp l).2 a) (by rw [c,w,zero_smul])
  obtain ⟨u,p⟩ := t.exact_field d.two ((t.pool_iff _).mp l).1 (v _ y)
  have nu : u ≠ 0 := by
    intro e
    obtain ⟨a,z⟩ := normalized_dot n
    rw [dotProduct_comm] at z
    have b := c a
    rw [← p,t.field_eq,e,map_zero,map_zero,map_zero,z,one_smul] at b
    exact sample_ne n m b.symm
  have b : rk (r.pairedGrid u) ≤ rk (dotLeft x) := by
    apply rk_mono
    intro a q
    have w := v a ((dotProduct_comm a x).trans q)
    rw [← p,t.field_eq] at w
    have o := t.base_inj (w.trans (map_zero _).symm)
    change r.slice a u = 0
    rw [← t.read,o,map_zero]
  have w := ((grid_rank d.no nu).trans b).trans (LinearMap.range (dotLeft x)).finrank_le
  rw [finrank_self] at w
  contradiction

end Chart

theorem Equations.root {e : Equations} {x : V} {s : Two}
    (f : value x s e.f = 0) (g : value x s e.g = 0)
    (q : value x s e.q = 0) (p : value x s e.p = 0) :
    sample 2 x s ∈ e.solutions 0 := by
  rw [e.sol_iff]
  intro a
  change value x s (e.applyFour (a.val.1,a.val.2)) = 0
  rw [e.four_eq,map_add,combine_value,combine_value,f,g,q,p]
  simp

end Rank41.Ten

#print axioms Rank41.Ten.Chart.no_sample
#print axioms Rank41.Ten.Equations.root
