import SevenWeak

/-! # A ten-dimensional ceiling for all physical blocks -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y}

namespace Presentation
variable (p : Presentation r m)

def readout := (m.assembleAt m.z).comp p.response

def physical := (m.weak r).map p.readout

theorem loss :
    14 ≤ finrank ℂ ((m.weak r ⊓ LinearMap.ker p.readout).map (m.evaluation (firstSlot r))) := by
  apply le_trans (m.constant_rank r).ge
  apply Submodule.finrank_mono
  rintro _ ⟨M,rfl⟩
  refine ⟨m.trace.smulRight M,⟨?_,p.assemble_zero M⟩,m.constant_eq M⟩
  exact ⟨M.val.mulVecLin,(m.constant_eq M).symm⟩

theorem ceiling : finrank ℂ p.physical ≤ 10 := by
  let : AddCommGroup (firstSlot r) := Module.addCommMonoidToAddCommGroup ℂ
  have a := switch_rank (m.weak r) p.readout (m.evaluation (firstSlot r))
  have l : (m.weak r ⊓ LinearMap.ker (m.evaluation (firstSlot r))).map p.readout ≤
      ((m.solutions (firstSlot r)).map p.response).map (m.assembleAt m.z) := by
    rintro _ ⟨f,h,rfl⟩
    exact ⟨_,⟨f,h.2,rfl⟩,rfl⟩
  have d := (Submodule.finrank_mono l).trans ((Submodule.finrank_map_le _ _).trans
    p.response_bound)
  exact (show ∀ a b c e : ℕ, a+b=c+e → 14≤b → c≤16 → e≤8 → a≤10 by intros;omega)
    _ _ _ _ a p.loss (m.weak_dim r) d

theorem contains {M : Mat4} (l : M ∈ firstSlot r) {B : End ℂ V}
    (h : B ∈ C) (z : ∀ a, M *ᵥ B a = 0) :
    blocks r.F M (p.s.comp B) ∈ p.physical := by
  have su : Function.Surjective m.represent :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_linearMap,finrank_self,mul_one])).mp m.represent_inj
  obtain ⟨x,rfl⟩ := m.sur.ge h
  obtain ⟨q,rfl⟩ := su x
  let u : firstSlot r := ⟨M,l⟩
  refine ⟨q.smulRight u,m.weak_iff.mpr ?_,p.assembled_atom q u m.z⟩
  intro a
  exact (m.eval_atom_at q u m.z a).trans (z a)

end Presentation

end Rank41.Seven

#print axioms Rank41.Seven.Presentation.ceiling
#print axioms Rank41.Seven.Presentation.contains
