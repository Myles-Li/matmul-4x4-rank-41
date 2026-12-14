import CyclicRoom

/-! # Invariance and first differences of the image -/

noncomputable section
namespace Rank41.Cyclic
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv
open Rank41.Seven (Action axis switch_rank line_comparison common_image)

variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] {y : V}

namespace Model
variable (m : Model X y)

def onRows : Action (Target X) where
  op i := (m.action.op i).lcomp ℂ V
  comm i j h := by
    apply LinearMap.ext
    intro x
    change h (m.action.op j (m.action.op i x)) = h (m.action.op i (m.action.op j x))
    rw [m.action.comm]

def delta (v : V) (i : Fin 4) : End ℂ (Target X) := (m.stepAt v i).lcomp ℂ V

theorem delta_apply (v : V) (i : Fin 4) (g : (Target X)) (x : X) :
    m.delta v i g x = g (m.stepAt v i x) := rfl

theorem delta_eq (v : V) (i : Fin 4) (g : (Target X)) :
    m.delta v i g = m.onRows.op i g - v i • g := by
  apply LinearMap.ext
  intro x
  rw [m.delta_apply,m.step_eq,map_sub,map_smul]
  rfl

end Model

variable {r : Radial 40} {m : Model X y} {v : V}

namespace Rows
variable (w : Rows r m)

theorem single_iff {g : (Target X)} :
    g ∈ single (m := m) v ↔ ∀ i, m.delta v i g = 0 := by
  simp only [m.delta_eq,sub_eq_zero]
  exact ⟨fun h i => LinearMap.ext (h i),fun h i x => LinearMap.congr_fun (h i) x⟩

theorem closed : m.onRows.Invariant w.image := by
  rintro i _ ⟨f,l,rfl⟩
  refine ⟨f.comp (m.dual.action.op i),?_,LinearMap.ext (fun x => (w.linear i f x).symm)⟩
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro x
  rw [m.dual.eval_shift (D := m.dual.action.op i) (m.dual.action.comm i),LinearMap.mem_ker.mp l]
  rfl

theorem shifted {D : End ℂ X} (k : m.Central D) :
    (w.shift k).image = w.image.map (D.lcomp ℂ V) := by
  apply le_antisymm
  · rintro _ ⟨f,h,rfl⟩
    exact ⟨_,⟨_,h,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨f,h,rfl⟩,rfl⟩
  exact ⟨_,h,rfl⟩

theorem delta_mem (v : V) (i : Fin 4) {g : (Target X)} (h : g ∈ w.image) :
    m.delta v i g ∈ w.image := by
  rw [m.delta_eq]
  exact w.image.sub_mem (w.closed i _ h) (w.image.smul_mem _ h)

theorem delta_excess {x : Dual ℂ X} (e : m.dual.action.Eigen v x)
    (i : Fin 4) {g : (Target X)} (h : g ∈ w.image) :
    m.delta v i g ∈ w.excess x := by
  obtain ⟨f,l,rfl⟩ := h
  refine ⟨f.comp (m.dual.stepAt v i),⟨?_,?_⟩,?_⟩
  · apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    rw [m.dual.eval_shift (m.dual.step_central _ _),LinearMap.mem_ker.mp l]
    rfl
  · change (f (m.dual.stepAt v i x)).val = 0
    rw [m.dual.step_eq,e i,sub_self,map_zero];rfl
  let : AddCommGroup (firstSlot r) := Module.addCommMonoidToAddCommGroup ℂ
  have a : f.comp (m.dual.stepAt v i) = f.comp (m.dual.action.op i) - v i • f := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply,m.dual.step_eq,map_sub,map_smul]
    rfl
  rw [a,map_sub,map_smul,m.delta_eq]
  exact congrArg (· - v i • w.p f) (LinearMap.ext (fun z => (w.linear i f z).symm))

end Rows

end Rank41.Cyclic

#print axioms Rank41.Cyclic.Rows.closed
#print axioms Rank41.Cyclic.Rows.delta_excess
