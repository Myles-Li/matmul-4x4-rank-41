import CyclicDirections

/-! # A detected first difference belongs to the channel image -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}

variable {r : Radial 40} {m : Model X y} {v : V}

namespace Root
variable (b : Root m v)

variable (w : Rows r m)

def read (a : Fin 40) (f : (Source X r)) : Dual ℂ (Dual ℂ X) :=
  (r.F.left a).comp ((firstSlot r).subtype.comp f)

theorem step_read {a : Fin 40} (k : a ∉ r.I) {f : (Source X r)}
    (l : f ∈ m.dual.solutions (firstSlot r)) (t : b.Tangent (w.p f))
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
    (p : b.h ∈ w.image) {f : (Source X r)}
    (l : f ∈ m.dual.solutions (firstSlot r)) (t : b.Tangent (w.p f)) :
    b.point (w.p f) ∈ LinearMap.range (w.channels a) := by
  let β := r.F.right a (vecMulVec v (b.h m.z))
  let q := (read a f).comp (w.channels a)
  have j : b.h m.z ∈ w.output v := ⟨_,⟨p,b.pure⟩,rfl⟩
  obtain ⟨x,d,n⟩ := w.detector k j e
  obtain ⟨c,hc⟩ := m.line_eigen d n b.eigen
  have u : b.eta ∈ LinearMap.range (w.channels a) :=
    hc.symm ▸ (LinearMap.range (w.channels a)).smul_mem c ⟨_,rfl⟩
  have d' (i) : m.dual.stepAt v i q = (β * b.direction (w.p f) i) • b.eta := by
    unfold q eta point
    apply LinearMap.ext
    intro x
    rw [m.dual_step,LinearMap.smul_apply]
    exact b.step_read w k l t i x
  have g : m.dual.action.Eigen v (q - β • b.point (w.p f)) := by
    intro i
    apply sub_eq_zero.mp
    rw [← m.dual.step_eq,map_sub,d',map_smul,b.step_point t,smul_smul,sub_self]
  obtain ⟨c',hc'⟩ := m.line_eigen b.eigen b.nz g
  apply ((LinearMap.range (w.channels a)).smul_mem_iff e).mp
  change β • b.point (w.p f) ∈ _
  rw [← sub_sub_cancel q (β • b.point (w.p f)),hc']
  exact (LinearMap.range (w.channels a)).sub_mem (m.transfer (w.central a) (read a f)) ((LinearMap.range _).smul_mem _ u)

end Root

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Root.observe
