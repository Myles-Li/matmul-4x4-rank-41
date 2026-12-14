import PolesFactor

/-! # Three distinct collisions on a group of four -/

noncomputable section
namespace Rank41.Poles
open Module Motion Extn Filter


theorem three_collisions {x y z p q r A B : ℂ → ℂ} {d : ℕ} {a : ℂ}
    (hx : LinearFactor x) (hy : LinearFactor y) (hz : LinearFactor z)
    (xy : ∀ t, y t = 0 → x t ≠ 0) (xz : ∀ t, z t = 0 → x t ≠ 0)
    (yz : ∀ t, z t = 0 → y t ≠ 0)
    (u : Curve A) (v : Curve B)
    (an : ∀ t, x t = 0 ∨ y t = 0 → A t ≠ 0)
    (bn : ∀ t, z t = 0 → B t ≠ 0)
    {c e : ℂ}
    (first : ∀ t, p t * A t = q t * c * x t * y t)
    (last : ∀ t, p t * B t = r t * e * x t * z t)
    (hp : Runs p d a) (m : 3 ≤ d) (na : a ≠ 0) :
    ∃ (g : ℂ → ℂ) (b : ℂ), Runs g (d-3) b ∧ b ≠ 0 ∧
      ∀ t, DivAt g p t ∨ DivAt g q t ∨ DivAt g r t := by
  have z₀ (t) (k : x t = 0 ∨ y t = 0 ∨ z t = 0) : p t = 0 := by
    rcases k with a|a|a
    · have j := first t
      rw [a,mul_zero,zero_mul] at j
      exact (mul_eq_zero.mp j).resolve_right (an t (.inl a))
    · have j := first t
      rw [a,mul_zero] at j
      exact (mul_eq_zero.mp j).resolve_right (an t (.inr a))
    have j := last t
    rw [a,mul_zero] at j
    exact (mul_eq_zero.mp j).resolve_right (bn t a)
  obtain ⟨g,b,k,l,h⟩ := divide_three hx hy hz xy xz yz hp m na z₀
  refine ⟨g,b,k,l,fun t => ?_⟩
  by_cases zt : z t = 0
  · right; right
    refine ⟨_,_,hy.curve.smul v,Curve.const e,mul_ne_zero (yz t zt) (bn t zt),?_⟩
    filter_upwards [hx.nonzero,hz.nonzero] with s xs zs
    apply mul_right_cancel₀ (mul_ne_zero xs zs)
    change g s * (y s * B s) * (x s * z s) = r s * e * (x s * z s)
    calc
      _ = p s * B s := by rw [h]; ring
      _ = _ := by rw [last,mul_assoc (r s * e)]
  by_cases kt : x t = 0 ∨ y t = 0
  · right; left
    refine ⟨_,_,hz.curve.smul u,Curve.const c,mul_ne_zero zt (an t kt),?_⟩
    filter_upwards [hx.nonzero,hy.nonzero] with s xs ys
    apply mul_right_cancel₀ (mul_ne_zero xs ys)
    change g s * (z s * A s) * (x s * y s) = q s * c * (x s * y s)
    calc
      _ = p s * A s := by rw [h]; ring
      _ = _ := by rw [first,mul_assoc (q s * c)]
  push Not at kt
  left
  refine ⟨_,_,(hx.curve.smul hy.curve).smul hz.curve,Curve.const 1,
    mul_ne_zero (mul_ne_zero kt.1 kt.2) zt,Eventually.of_forall fun s => ?_⟩
  rw [h,smul_eq_mul,smul_eq_mul,mul_one]
  ring

end Rank41.Poles

#print axioms Rank41.Poles.three_collisions

