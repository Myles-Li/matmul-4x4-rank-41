import SevenDirections

/-! # Detecting a first derivative on every channel that sees its eigenmap -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y} {v : V}

namespace Root
variable (b : Root m v)

variable (w : Rows r m)

def read (a : Fin 40) (f : Source r) : X →ₗ[ℂ] ℂ :=
  (r.F.left a).comp ((firstSlot r).subtype.comp f)

theorem step_read {a : Fin 40} (k : a ∉ r.I) {f : Source r}
    (l : f ∈ m.solutions (firstSlot r)) (t : b.Tangent (w.p f))
    (i : Fin 4) (x : X) :
    read a f (w.channels a (m.stepAt v i x)) =
      (r.F.right a (vecMulVec v (b.h m.z)) * b.direction (w.p f) i) • b.scalar b.h x := by
  have q : m.assembled (w.p f) (m.stepAt v i x) =
      b.direction (w.p f) i • m.assembled b.h x := by
    ext j s
    change w.p f (m.action.op j (m.stepAt v i x)) s =
      (b.direction (w.p f) i • b.h (m.action.op j x)) s
    rw [← m.step_central v i j x,b.step t]
  change r.F.left a (f _).val = _
  rw [w.formula _ k f l,q,map_smul,m.outer_eval b.pure,b.value x,vecMulVec_smul,map_smul]
  simp only [smul_eq_mul]
  ring

theorem observe {a : Fin 40} (k : a ∉ r.I)
    (e : r.F.right a (vecMulVec v (b.h m.z)) ≠ 0)
    (p : b.h ∈ w.image) {f : Source r}
    (l : f ∈ m.solutions (firstSlot r)) (t : b.Tangent (w.p f)) :
    b.point (w.p f) ∈ LinearMap.range (w.channels a) := by
  let β := r.F.right a (vecMulVec v (b.h m.z))
  let q := w.channels a (m.represent (read a f))
  have j : b.h m.z ∈ w.output v := ⟨_,⟨p,b.pure⟩,rfl⟩
  obtain ⟨x,d,n⟩ := w.detector k j e
  obtain ⟨c,hc⟩ := m.line_eigen d n b.eigen
  have u : b.eta ∈ LinearMap.range (w.channels a) :=
    hc.symm ▸ (LinearMap.range (w.channels a)).smul_mem c ⟨_,rfl⟩
  have d' (i) : m.stepAt v i q = (β * b.direction (w.p f) i) • b.eta := by
    unfold q eta point
    rw [← m.represent_comp (w.central a),← m.represent_comp (m.step_central _ _),← map_smul]
    exact congrArg m.represent (LinearMap.ext (b.step_read w k l t i))
  have g : m.action.Eigen v (q - β • b.point (w.p f)) := by
    intro i
    apply sub_eq_zero.mp
    rw [← m.step_eq,map_sub,d',map_smul,b.step_point t,smul_smul,sub_self]
  obtain ⟨c',hc'⟩ := m.line_eigen b.eigen b.nz g
  apply ((LinearMap.range (w.channels a)).smul_mem_iff e).mp
  change β • b.point (w.p f) ∈ _
  rw [← sub_sub_cancel q (β • b.point (w.p f)),hc']
  exact (LinearMap.range (w.channels a)).sub_mem ⟨_,rfl⟩ ((LinearMap.range _).smul_mem _ u)

end Root

end Rank41.Seven

#print axioms Rank41.Seven.Root.observe
