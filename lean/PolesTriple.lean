import PolesQuartet

/-! # The three forced factors in a four-label trajectory -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil
variable {r : Radial 40} {s : Finset (Fin 40)} {f : Trajectory r}

theorem Row.contract_zero (p : Row r s) {b : V} {u : r.pairSpace} (x y : T)
    (h : pairing p.C (syn r u (read r (r.panel b x) * read r (r.panel b y))) = 0) :
    ∑ i : ↥s, word r u i * p.weight i *
      read r (r.panel b x) i * read r (r.panel b y) i = 0 := by
  let m (i : Fin 40) := word r u i * p.weight i *
    read r (r.panel b x) i * read r (r.panel b y) i
  have z : ∑ i, m i = 0 := by
    rw [syn_eq,r.pair_out] at h
    rw [← h]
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

namespace Quartet
variable (q : Quartet f s)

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
  have z := q.p.contract_zero (q.panelPoint j t) (q.panelPoint k t) (q.test t _ _)
  rw [← q.j.sum_comp] at z
  simp only [read_point] at z
  exact z

end Quartet

namespace Quartet
variable (q : Quartet f s)

def coeff (i j : Fin 4) (t : ℂ) :=
  q.p.weight (q.j 0) * q.gap 0 i t * q.gap 0 j t

theorem coeff_curve {i j : Fin 4} (a : 0 ≠ i) (b : 0 ≠ j) :
    Curve (q.coeff i j) :=
  ((Curve.const _).smul (q.factor a).curve).smul (q.factor b).curve

theorem coeff_safe {i j : Fin 4} {t : ℂ} (a : q.gap 0 i t ≠ 0) (b : q.gap 0 j t ≠ 0) :
    q.coeff i j t ≠ 0 := mul_ne_zero (mul_ne_zero (q.good _) a) b

theorem rel_one (t : ℂ) :
    f.component (q.j 0) t * q.coeff 2 3 t =
      f.component (q.j 1) t * (-q.p.weight (q.j 1)) * q.gap 1 2 t * q.gap 1 3 t := by
  have h := q.moment 2 3 t
  rw [Fin.sum_univ_four] at h
  simp only [gap_self,mul_zero,zero_mul,add_zero] at h
  unfold coeff
  linear_combination h

theorem rel_two (t : ℂ) :
    f.component (q.j 0) t * q.coeff 1 3 t =
      f.component (q.j 2) t * q.p.weight (q.j 2) * q.gap 1 2 t * q.gap 2 3 t := by
  have h := q.moment 1 3 t
  rw [Fin.sum_univ_four,q.gap_swap 2 1] at h
  simp only [gap_self,mul_zero,zero_mul,add_zero] at h
  unfold coeff
  linear_combination h

include q in
theorem payment : f.Pays s (f.d-3) := by
  have x : LinearFactor (q.gap 1 2) := q.factor (by decide)
  have y : LinearFactor (q.gap 1 3) := q.factor (by decide)
  have z : LinearFactor (q.gap 2 3) := q.factor (by decide)
  have u : Curve (q.coeff 2 3) := q.coeff_curve (by decide) (by decide)
  have v : Curve (q.coeff 1 3) := q.coeff_curve (by decide) (by decide)
  obtain ⟨g,b,a,n,c⟩ := three_collisions x y z
    (fun t h => q.cross (by decide) (by decide) (by decide) t h)
    (fun t h => q.cross (by decide) (by decide) (by decide) t h)
    (fun t h => q.cross (by decide) (by decide) (by decide) t h) u v
    (by
      intro t h
      rcases h with h|h
      · exact q.coeff_safe (q.cross (by decide) (by decide) (by decide) t h)
          (q.cross (by decide) (by decide) (by decide) t h)
      exact q.coeff_safe (q.cross (by decide) (by decide) (by decide) t h)
        (q.cross (by decide) (by decide) (by decide) t h))
    (fun t h => q.coeff_safe (q.cross (by decide) (by decide) (by decide) t h)
      (q.cross (by decide) (by decide) (by decide) t h))
    q.rel_one q.rel_two (f.component_runs (q.j 0)) f.degree q.regular
  refine ⟨q.p,g,b,a,n,fun t => ?_⟩
  rcases c t with h|h|h
  · exact ⟨_,q.good 0,h⟩
  · exact ⟨_,q.good 1,h⟩
  · exact ⟨_,q.good 2,h⟩

end Quartet

end Rank41.Poles

#print axioms Rank41.Poles.Quartet.payment
