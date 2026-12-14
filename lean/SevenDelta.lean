import SevenRoom

/-! # The action on rows and the subspace of excess rows -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

def onRows : Action Target where
  op i := (m.action.op i).lcomp ℂ V
  comm i j h := by
    apply LinearMap.ext
    intro x
    change h (m.action.op j (m.action.op i x)) = h (m.action.op i (m.action.op j x))
    rw [m.action.comm]

def delta (v : V) (i : Fin 4) : End ℂ Target := (m.stepAt v i).lcomp ℂ V

theorem delta_apply (v : V) (i : Fin 4) (g : Target) (x : X) :
    m.delta v i g x = g (m.stepAt v i x) := rfl

theorem delta_eq (v : V) (i : Fin 4) (g : Target) :
    m.delta v i g = m.onRows.op i g - v i • g := by
  apply LinearMap.ext
  intro x
  rw [m.delta_apply,m.step_eq,map_sub,map_smul]
  rfl

end Model

variable {r : Radial 40} {m : Model C y} {v : V}

namespace Rows
variable (w : Rows r m)

theorem single_iff {g : Target} :
    g ∈ single (m := m) v ↔ ∀ i, m.delta v i g = 0 := by
  simp only [m.delta_eq,sub_eq_zero]
  exact ⟨fun h i => LinearMap.ext (h i),fun h i x => LinearMap.congr_fun (h i) x⟩

theorem closed : m.onRows.Invariant w.image := by
  rintro i _ ⟨f,l,rfl⟩
  refine ⟨f.comp (m.action.op i),?_,LinearMap.ext (fun x => (w.linear i f x).symm)⟩
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro x
  rw [m.eval_shift (D := m.action.op i) (m.action.comm i),LinearMap.mem_ker.mp l]
  rfl

theorem shifted {D : End ℂ X} (k : m.Central D) :
    (w.shift k).image = w.image.map (D.lcomp ℂ V) := by
  apply le_antisymm
  · rintro _ ⟨f,h,rfl⟩
    exact ⟨_,⟨_,h,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨f,h,rfl⟩,rfl⟩
  exact ⟨_,h,rfl⟩

theorem delta_mem (v : V) (i : Fin 4) {g : Target} (h : g ∈ w.image) :
    m.delta v i g ∈ w.image := by
  rw [m.delta_eq]
  exact w.image.sub_mem (w.closed i _ h) (w.image.smul_mem _ h)

theorem delta_excess {x : X} (e : m.action.Eigen v x)
    (i : Fin 4) {g : Target} (h : g ∈ w.image) :
    m.delta v i g ∈ w.excess x := by
  obtain ⟨f,l,rfl⟩ := h
  refine ⟨f.comp (m.stepAt v i),⟨?_,?_⟩,?_⟩
  · apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    rw [m.eval_shift (m.step_central _ _),LinearMap.mem_ker.mp l]
    rfl
  · change (f (m.stepAt v i x)).val = 0
    rw [m.step_eq,e i,sub_self,map_zero];rfl
  let : AddCommGroup (firstSlot r) := Module.addCommMonoidToAddCommGroup ℂ
  have a : f.comp (m.stepAt v i) = f.comp (m.action.op i) - v i • f := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.comp_apply,m.step_eq,map_sub,map_smul]
    rfl
  rw [a,map_sub,map_smul,m.delta_eq]
  exact congrArg (· - v i • w.p f) (LinearMap.ext (fun z => (w.linear i f z).symm))

end Rows

end Rank41.Seven

#print axioms Rank41.Seven.Rows.closed
#print axioms Rank41.Seven.Rows.delta_excess
