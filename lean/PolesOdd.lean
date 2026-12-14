import PolesNormal

/-! # The physical rows cannot stay in a hyperplane -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Filter

namespace Family
variable (f : Family r)

theorem spanning : ∃ t, SpansRows (f.response t) := by
  by_contra! bad
  obtain ⟨u,v,d,k,nv,nu,e,l⟩ := f.normal_section bad
  obtain ⟨c,hc⟩ := normalized_dot f.line.nz
  rw [dotProduct_comm] at hc
  obtain ⟨x,hx⟩ := normalized_dot nv
  obtain ⟨a,ha⟩ := pair_scale (f.limit_independent hc)
    (v := v) (fun i => project_zero (l i) _ _)
  have m : extended (f.top c) x ≠ 0 := by
    intro z
    have k := ha x
    change a * extended (f.top c) x = _ at k
    rw [z,mul_zero,hx,one_pow] at k
    exact zero_ne_one k
  let P (y : V) (t : ℂ) := extended (f.pos c t) y
  let Q (y : V) (t : ℂ) := (u t ⬝ᵥ y)^2
  let p (t : ℂ) := t^4 * P x t
  let q (t : ℂ) := t^4 * Q x t
  have cross (t : ℂ) (y : V) : P x t * Q y t = Q x t * P y t := by
    obtain ⟨b,h⟩ := pair_scale (f.position_independent hc t)
      (v := u t) (fun i => project_zero (e t i) _ _)
    change ∀ z, b * P z t = Q z t at h
    rw [← h,← h]
    ring
  have local_eq (y : V) (t : ℂ) : p t * Q y t = q t * P y t := by
    unfold p q
    rw [mul_assoc,mul_assoc,cross]
  have left : Regular p q := by
    intro t
    obtain ⟨y,hy⟩ := normalized_dot (nu t)
    have nz : Q y t ≠ 0 := by simp [Q,hy]
    exact ⟨Q y,P y,(run_square k y).curve,f.pos_curve c y,nz,
      Eventually.of_forall (local_eq y)⟩
  have right : Regular q p := by
    intro t
    obtain ⟨y,hy⟩ := normalized_dot (nu t)
    obtain ⟨b,h⟩ := pair_scale (f.position_independent hc t)
      (v := u t) (fun i => project_zero (e t i) _ _)
    have nz : P y t ≠ 0 := by
      intro z
      have j : b * P y t = Q y t := h y
      rw [z,mul_zero] at j
      simp [Q,hy] at j
    exact ⟨P y,Q y,f.pos_curve c y,(run_square k y).curve,nz,
      Eventually.of_forall (fun a => (local_eq y a).symm)⟩
  have rp := f.volume_runs c x
  have rq : Runs q (4 + 2*d) 1 := by
    have j := run_four.smul (run_square k x)
    rw [hx,one_pow,one_smul] at j
    exact j
  have a₁ := left.degree rp rq (nonzero_generic rp m).exists one_ne_zero
  have a₂ := right.degree rq rp (nonzero_generic rq one_ne_zero).exists m
  omega

theorem extra {r : Radial 40} (f : Family r) (two : r.I.card = 2) : Nonempty (Extra f) := by
  obtain ⟨_,h⟩ := f.spanning
  exact extra_of_rows two f h

end Family

end Rank41.Poles

#print axioms Rank41.Poles.Family.extra

