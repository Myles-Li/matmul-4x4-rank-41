import PolesMoment

/-! # The three local losses saved by a four-label group -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {r : Radial 40} {s : Finset (Fin 40)} {f : Family r}

open Pencil


namespace Quad
variable (q : Quad f s)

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

end Quad

end Rank41.Poles

#print axioms Rank41.Poles.Quad.payment

