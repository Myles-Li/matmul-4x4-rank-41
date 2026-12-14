import ExtraFixedRows

/-! # A centered lift at a chosen parameter -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s) (f : Arc s)

theorem reduce_center (a : ℂ) {z : ℂ → V} {n : ℕ} {v : V} (m : 0 < n) (h : Runs z (n+1) v) :
    ∃ w : ℂ → Words 40, ∃ u, Runs w n u ∧ w a = read r (p.center (r.surface f.b (z a))) ∧
      ∀ t x, s.Z (f.u t) (w t * read r (r.panel (f.a+t • f.b) x)) =
        s.effects.mkQ (vecMulVec (z t) (f.takeRow t x)) := by
  let A := ((read r).comp p.center).comp (r.surface f.b)
  let L := fun t => (t-a)^n • read r (p.center (r.surface (f.a+t • f.b) v))
  have g : Runs (fun t : ℂ => r.surface (f.a+t • f.b) v) 1 (r.surface f.b v) := by
    simp only [surface_apply,vecMulVec_add,vecMulVec_smul,map_add,map_smul]
    exact Runs.succ _ (.const _)
  have k : Runs L (n+1) (A v) := by
    have q := (Arc.shifted_pow a n).smul ((g.map p.center).map (read r))
    rw [one_smul] at q
    exact q
  have q := (h.map A).add (k.map (-(LinearMap.id : Words 40 →ₗ[ℂ] Words 40)))
  simp only [LinearMap.neg_apply,LinearMap.id_apply,add_neg_cancel] at q
  obtain ⟨u,hq⟩ := q.lower
  refine ⟨_,u,hq,?_,?_⟩
  · simp [L,m.ne',A]
  intro t x
  change s.Z (f.u t) ((read r (p.center (r.surface f.b (z t))) + -L t) *
    read r (r.panel (f.a+t • f.b) x)) = _
  rw [add_mul,neg_mul,map_add,map_neg]
  unfold L
  rw [smul_mul_assoc,map_smul,p.centered f.trial (f.finite t),
    p.centered f.trial (f.finite t),f.killed,vecMulVec_zero,map_zero,smul_zero,neg_zero,add_zero]
  rfl

theorem lift_row (e : Eligible (entries r.A) (entries r.N)) (a : ℂ) (x : T)
    {z : ℂ → V} {n : ℕ} {v : V} (m : 2 ≤ n) (h : Runs z n v)
    (q : p.c ⬝ᵥ z a = 0 ∨ vecMul p.c (r.panel (f.a+a • f.b) x) = 0) :
    ∃ w : ℂ → Words 40, ∃ u, Runs w (n-1+movingCost x) u ∧
      s.restrictedSyn (f.u a) (coordinateMap s.restᶜ (w a)) =
        vecMulVec (z a) (f.takeRow a x) ∧
      ∀ t, s.Z (f.u t) (w t) = s.effects.mkQ (vecMulVec (z t) (f.takeRow t x)) := by
  have h' : Runs z (n-1+1) v := by rwa [show n-1+1 = n by omega]
  obtain ⟨w,l,d,vw,hw⟩ := p.reduce_center f a (by omega) h'
  obtain ⟨y,rp⟩ := f.fixed_panel x
  have g := d.bilinear (LinearMap.mul ℂ (Words 40)) (rp.map (read r))
  refine ⟨_,_,g,?_,fun t => hw t x⟩
  rw [vw]
  exact p.lifted f.trial e (f.finite a) (f.line.free_at a) x f.b (z a) q

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.lift_row
