import ExtraExtendTwenty

/-! # Lowering the degree of a correction without changing its value at a chosen point -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Arc
variable (f : Arc s)

theorem aligned_field (t : ℂ) (i : Fin 6) (x : V) :
    s.Z (f.u t) (read r (r.surface (f.a+t • f.b) x) * read r (f.panel t i)) = 0 := by
  rw [panel,s.field f.trial.g.cov (f.finite t),f.killed,vecMulVec_zero,map_zero]

theorem shifted_pow (a : ℂ) (n : ℕ) :
    Runs (fun t : ℂ => (t-a)^n) n 1 := by
  have j : Runs (fun t : ℂ => t-a) 1 1 := by
    simpa only [smul_eq_mul,mul_one,sub_eq_neg_add] using Runs.succ (-a) (Runs.const (1 : ℂ))
  simpa using run_pow j n

theorem surface_run (x : V) :
    Runs (fun t : ℂ => read r (r.surface (f.a+t • f.b) x)) 1 (read r (r.surface f.b x)) := by
  simp only [surface_apply,vecMulVec_add,vecMulVec_smul,map_add,map_smul]
  exact Runs.succ _ (.const _)

theorem reduce (a : ℂ) {z : ℂ → V} {n : ℕ} {v : V} (m : 0 < n) (h : Runs z (n+1) v) :
    ∃ w : ℂ → Words 40, ∃ u, Runs w n u ∧ w a = read r (r.surface f.b (z a)) ∧
      ∀ t i, s.Z (f.u t) (w t * read r (f.panel t i)) =
        s.effects.mkQ (vecMulVec (z t) (vecMul f.b (f.response t i))) := by
  let A := (read r).comp (r.surface f.b)
  let L := fun t => (t-a)^n • read r (r.surface (f.a+t • f.b) v)
  have k : Runs L (n+1) (A v) := by
    have p := (shifted_pow a n).smul (f.surface_run v)
    rw [one_smul] at p
    exact p
  have q := (h.map A).add (k.map (-(LinearMap.id : Words 40 →ₗ[ℂ] Words 40)))
  simp only [LinearMap.neg_apply,LinearMap.id_apply,add_neg_cancel] at q
  obtain ⟨u,hq⟩ := q.lower
  refine ⟨_,u,hq,?_,?_⟩
  · simp [L,m.ne',A]
  intro t i
  change s.Z (f.u t) ((read r (r.surface f.b (z t)) + -L t) * read r (f.panel t i)) = _
  rw [add_mul,neg_mul,map_add,map_neg]
  unfold L
  rw [smul_mul_assoc,map_smul,f.aligned_field,smul_zero,neg_zero,add_zero,panel,
    s.field f.trial.g.cov (f.finite t)]
  rfl

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.reduce
