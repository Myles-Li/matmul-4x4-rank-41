import OrbitJoint

/-! # Pulling the row equations back to a cyclic module -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {D U X : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}


variable {p : Motion D y} {q : Motion U y} {r : Radial 40} {m : Model X y}

def assemble (q : Motion U y) (g : U →ₗ[ℂ] V) (x : U) : Mat4 :=
  Matrix.of fun i => g (q.action.op i x)

structure Equations (r : Radial 40) (p : Motion D y) (q : Motion U y) where
  cov : r.Covered
  full : Seven.Model.FullColumn (firstSlot r)
  response : (D →ₗ[ℂ] firstSlot r) →ₗ[ℂ] U →ₗ[ℂ] V
  channel : Fin 40 → U →ₗ[ℂ] D
  central : ∀ i, q.Intertwines p (channel i)
  linear : ∀ i f x, response f (q.action.op i x) = response (f.comp (p.action.op i)) x
  formula : ∀ i ∉ r.I, ∀ f ∈ p.solutions (firstSlot r), ∀ x,
    r.F.left i (f (channel i x)).val = r.F.right i (assemble q (response f) x)

namespace Equations
variable (w : Equations r p q)

def restrict {j : D →ₗ[ℂ] Dual ℂ X} {s : X →ₗ[ℂ] U}
    (a : p.Intertwines m.dual j) (b : m.Intertwines q s) : Rows r m where
  cov := w.cov
  full := w.full
  p := (s.lcomp ℂ V).comp (w.response.comp (j.lcomp ℂ (firstSlot r)))
  channels i := j.comp ((w.channel i).comp s)
  central i k x := by
    simp only [LinearMap.comp_apply,b k,w.central i k,a k]
  linear := by
    intro i f x
    change w.response (f.comp j) (s (m.action.op i x)) =
      w.response ((f.comp (m.dual.action.op i)).comp j) (s x)
    have e : (f.comp j).comp (p.action.op i) = (f.comp (m.dual.action.op i)).comp j :=
      LinearMap.ext fun z => congrArg f (a i z)
    rw [b i,w.linear,e]
  formula := by
    intro i k f l x
    change r.F.left i ((f.comp j) (w.channel i (s x))).val =
      r.F.right i (m.assembled ((w.response (f.comp j)).comp s) x)
    rw [w.formula _ k _ (Motion.pull a l)]
    apply congrArg
    ext r' c
    exact congrFun (congrArg (w.response (f.comp j)) (b r' x).symm) c

end Equations

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Equations.restrict
