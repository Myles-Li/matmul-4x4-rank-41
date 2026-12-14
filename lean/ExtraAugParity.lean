import ExtraAugNormal

/-! # The four constrained images span the complementary row space -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s) (f : Arc s)

theorem complete_some (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (el : Eligible (entries r.A) (entries r.N)) {w : V} (kw : p.v ⬝ᵥ w = 1) :
    ∃ t, p.completeRows w (f.a+t • f.b) (f.u t) := by
  by_contra! bad
  obtain ⟨u,v,d,k,nv,nu,wu,wv,e,l⟩ := p.aug_normal f bad
  obtain ⟨c,hc⟩ := normalized_dot f.line.nz
  rw [dotProduct_comm] at hc
  obtain ⟨x,hx⟩ := normalized_dot nv
  have top : LinearIndependent ℂ (p.upper f c w) :=
    p.regular_frame f.base f.inf.nrm.1 f.trial el kw (f.limit_independent hc)
  have pos (t : ℂ) : LinearIndependent ℂ (p.augmented f c w t) :=
    p.regular_frame (f.finite t) (f.line.free_at t) f.trial el kw (f.position_independent fp fq hc t)
  obtain ⟨a,ha⟩ := pair_scale top
    (v := v) (augment_kill wv (fun i => project_zero (l i) _ _))
  have m : extended (p.upper f c w) x ≠ 0 := by
    intro z
    have k := ha x
    change a * extended (p.upper f c w) x = _ at k
    rw [z,mul_zero,hx,one_pow] at k
    exact zero_ne_one k
  let P (y : V) (t : ℂ) := extended (p.augmented f c w t) y
  let Q (y : V) (t : ℂ) := (u t ⬝ᵥ y)^2
  let pp (t : ℂ) := t^4 * P x t
  let q (t : ℂ) := t^4 * Q x t
  have cross (t : ℂ) (y : V) : P x t * Q y t = Q x t * P y t := by
    obtain ⟨b,h⟩ := pair_scale (pos t)
      (v := u t) (augment_kill (wu t) (fun i => project_zero (e t i) _ _))
    change ∀ z, b * P z t = Q z t at h
    rw [← h,← h]
    ring
  have local_eq (y : V) (t : ℂ) : pp t * Q y t = q t * P y t := by
    unfold pp q
    rw [mul_assoc,mul_assoc,cross]
  have left : Poles.Regular pp q := by
    intro t
    obtain ⟨y,hy⟩ := normalized_dot (nu t)
    have nz : Q y t ≠ 0 := by simp [Q,hy]
    exact ⟨Q y,P y,(run_square k y).curve,p.aug_curve f c w y,nz,
      Eventually.of_forall (local_eq y)⟩
  have right : Poles.Regular q pp := by
    intro t
    obtain ⟨y,hy⟩ := normalized_dot (nu t)
    obtain ⟨b,h⟩ := pair_scale (pos t)
      (v := u t) (augment_kill (wu t) (fun i => project_zero (e t i) _ _))
    have nz : P y t ≠ 0 := by
      intro z
      have j : b * P y t = Q y t := h y
      rw [z,mul_zero] at j
      simp [Q,hy] at j
    exact ⟨P y,Q y,p.aug_curve f c w y,(run_square k y).curve,nz,
      Eventually.of_forall (fun a => (local_eq y a).symm)⟩
  have rp := p.aug_runs f c w x
  have rq : Runs q (4 + 2*d) 1 := by
    have j := run_four.smul (run_square k x)
    rw [hx,one_pow,one_smul] at j
    exact j
  have a₁ := left.degree rp rq (nonzero_generic rp m).exists one_ne_zero
  have a₂ := right.degree rq rp (nonzero_generic rq one_ne_zero).exists m
  omega

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.complete_some
