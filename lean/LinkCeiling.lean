import LinkPhysical

/-! # Fourteen dimensions for the space of physical pairs -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t} (m : Model d)


namespace Model

theorem loss :
    14 ≤ finrank ℂ ((m.weak ⊓ LinearMap.ker m.readout).map m.evaluation) := by
  have p : LinearMap.range (m.evaluation.comp (simple m.z)) ≤
      (m.weak ⊓ LinearMap.ker m.readout).map m.evaluation := by
    rintro _ ⟨M,rfl⟩
    refine ⟨simple m.z M,⟨m.weak_simple _ _ ?_ ?_,m.central_zero M⟩,rfl⟩
    · intro u
      rw [m.zeroL];rfl
    intro u
    rw [m.zeroR];rfl
  have e := Submodule.finrank_mono p
  rwa [LinearMap.finrank_range_of_inj m.independent,first_dim] at e

theorem ceiling : finrank ℂ m.physical ≤ 14 := by
  let : AddCommGroup (firstSlot r) := Module.addCommMonoidToAddCommGroup ℂ
  have a := Seven.switch_rank m.weak m.readout m.evaluation
  have l : (m.weak ⊓ LinearMap.ker m.evaluation).map m.readout ≤
      ((LinearMap.ker m.evaluation).map m.response).map m.observe := by
    rintro _ ⟨f,h,rfl⟩
    exact ⟨_,⟨f,h.2,rfl⟩,rfl⟩
  have v := (Submodule.finrank_mono l).trans ((Submodule.finrank_map_le _ _).trans
    m.response_bound)
  exact (show ∀ a b c e : ℕ, a+b=c+e → 14≤b → c≤16 → e≤12 → a≤14 by intros;omega)
    _ _ _ _ a m.loss m.weak_dim v

theorem contains {T U : Tensor 40} (p : (T,U) ∈ d.secondMatch) {M : Mat4} (l : M ∈ firstSlot r)
    (h : ∀ u, T (vecMul u M) = 0) (k : ∀ u, U (vecMul u M) = 0) :
    (blocks r.F M T,blocks r.F M U) ∈ m.physical := by
  obtain ⟨x,e⟩ := m.matched.ge p
  have a : m.p (m.left x) = T := congrArg Prod.fst e
  have b : m.p (m.right x) = U := congrArg Prod.snd e
  refine ⟨simple x ⟨M,l⟩,m.weak_simple _ _ (by rw [a];exact h) (by rw [b];exact k),?_⟩
  rw [m.readout_at,a,b]

end Model

end Rank41.Ten

#print axioms Rank41.Ten.Model.ceiling
#print axioms Rank41.Ten.Model.contains
