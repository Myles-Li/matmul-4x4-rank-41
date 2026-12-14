import SevenPrescribe
import ExtnFactors

/-! # Division on an invariant subspace -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

namespace Model
variable (m : Model C y)

variable {L : Submodule ℂ Mat4}

def Central (D : End ℂ X) := ∀ i x, D (m.action.op i x) = m.action.op i (D x)

def stepAt (z : V) (i : Fin 4) := m.action.op i - z i • LinearMap.id

theorem step_eq (z : V) (i : Fin 4) (x : X) :
    m.stepAt z i x = m.action.op i x - z i • x := rfl

theorem step_central (z : V) (i : Fin 4) : m.Central (m.stepAt z i) := by
  intro j x
  rw [step_eq,step_eq,map_sub,map_smul,m.action.comm]

theorem eval_shift {D : End ℂ X} (d : m.Central D) (f : X →ₗ[ℂ] L) (x : X) :
    m.evaluation L (f.comp D) x = m.evaluation L f (D x) := by
  rw [m.evaluation_at,m.evaluation_at]
  exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.comp_apply,d]

theorem divide (full : FullColumn L) {D : End ℂ X} (d : m.Central D)
    {S : Submodule ℂ X} (p : m.action.Invariant S)
    {f : X →ₗ[ℂ] L} (m0 : f ∈ LinearMap.ker (m.evaluation L))
    (h : ∀ x ∈ S, D x = 0 → f x = 0) :
    ∃ g ∈ LinearMap.ker (m.evaluation L), ∀ x ∈ S, f x = g (D x) := by
  obtain ⟨u,q⟩ := Extn.factor_ker (D.domRestrict S) (f.domRestrict S)
    (fun x => h x.val x.property)
  have k (x) (m : x ∈ S) : f x = u (D x) := q ⟨x,m⟩
  have v : m.action.Invariant (S.map D) := by
    rintro i _ ⟨x,a,rfl⟩
    exact ⟨_,p i x a,d i x⟩
  obtain ⟨g,a,b⟩ := m.extend_solution full 0 (S.map D) v u (by
    rintro _ ⟨x,l,rfl⟩
    rw [← m.eval_shift d]
    change m.evaluation L _ x = 0
    rw [← show m.evaluation L f x = 0 from LinearMap.congr_fun (LinearMap.mem_ker.mp m0) _]
    rw [m.evaluation_at,m.evaluation_at]
    exact Finset.sum_congr rfl fun i _ => by rw [k _ (p i _ l)];rfl)
  exact ⟨g,a,fun x l => (k x l).trans (b _ ⟨x,l,rfl⟩).symm⟩

end Model

end Rank41.Seven

#print axioms Rank41.Seven.Model.divide
