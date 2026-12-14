import PolesGap

/-! # The quadratic relations on four labels -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {r : Radial 40} {s : Finset (Fin 40)} {f : Family r}

open Pencil


theorem Row.quadratic (p : Row r s) {b : V} {u : r.pairSpace} (h : Contact r b u) (x y : T) :
    ∑ i : ↥s, word r u i * p.weight i *
      read r (r.panel b x) i * read r (r.panel b y) i = 0 := by
  let m (i : Fin 40) := word r u i * p.weight i *
    read r (r.panel b x) i * read r (r.panel b y) i
  have z : ∑ i, m i = 0 := by
    rw [← map_zero (pairing p.C),← h.square_zero x y,r.pair_out]
    apply Finset.sum_congr rfl
    intro i _
    simp only [m,Row.weight,Pi.mul_apply]
    ring
  have k : ∑ i ∈ s, m i = ∑ i, m i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    by_cases a : p.weight i = 0
    · simp [m,a]
    have t : word r u i = 0 := by_contradiction fun n => hi (p.support a n)
    simp [m,t]
  exact (Finset.sum_subtype s (fun _ => Iff.rfl) m).symm.trans (k.trans z)

namespace Quad
variable (q : Quad f s)

def panelPoint (i : Fin 4) (t : ℂ) : T :=
  (Pi.single q.d 1, - measure r q.d (q.j i) (f.a+t • f.b), 0)

theorem read_point (i j : Fin 4) (t : ℂ) :
    read r (r.panel (f.a+t • f.b) (q.panelPoint j t)) (q.j i) = q.gap i j t := by
  have x : read r r.X (q.j i) = 1 :=
    (read_at _ _).trans (div_self (r.active_nonzero _ (q.p.active _)))
  simp only [panelPoint,panel_apply,zero_smul,add_zero,map_add,map_smul,
    Pi.add_apply,Pi.smul_apply,x,smul_eq_mul,mul_one,← sub_eq_add_neg]
  rw [← smul_eq_mul,← map_smul,← map_add]
  rfl

theorem moment (j k : Fin 4) (t : ℂ) :
    ∑ i : Fin 4, f.component (q.j i) t * q.p.weight (q.j i) *
      q.gap i j t * q.gap i k t = 0 := by
  have z := q.p.quadratic (f.finite t) (q.panelPoint j t) (q.panelPoint k t)
  rw [← q.j.sum_comp] at z
  simp only [read_point] at z
  exact z

end Quad

end Rank41.Poles

#print axioms Rank41.Poles.Row.quadratic
#print axioms Rank41.Poles.Quad.moment

