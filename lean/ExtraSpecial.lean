import ExtraOnlyTwo

/-! # An output direction outside the remaining squares -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s)

open Minor

include p in
theorem outside_square (t : Trial r s) (el : Eligible (entries r.A) (entries r.N))
    (d : finrank ℂ s.remaining = 15) (five : s.block.card = 5)
    (m : B ∈ r.onPlane b) (l : LinearIndependent ℂ (squares r b)) (u : outsideQuads s b ≠ ⊥) :
    ∃ L : Mat4, L ∈ s.effects ∧ L ∈ s.remaining ∧
      L ∉ (panelSpace.map (screen r b s.restᶜ)).map (s.restrictedSyn B) := by
  have a := s.effect_dim t.circuit
  rw [five] at a
  have j := Submodule.finrank_sup_add_finrank_inf_eq s.effects s.remaining
  have cap := (Submodule.finrank_le (s.effects ⊔ s.remaining)).trans dimM.le
  have n : 3 ≤ finrank ℂ (s.effects ⊓ s.remaining : Submodule ℂ Mat4) :=
    (show ∀ a b c d : ℕ, a+1=5 → b=15 → c+d=a+b → c≤16 → 3≤d by intros; omega) _ _ _ _ a d j cap
  have v := p.two_dim t el m l u
  by_contra! h
  have c : s.effects ⊓ s.remaining ≤ (panelSpace.map (screen r b s.restᶜ)).map (s.restrictedSyn B) :=
    fun x y => h _ y.1 y.2
  exact (by decide : ¬ 3 ≤ 2) (n.trans ((Submodule.finrank_mono c).trans v))

theorem square_in (s : Split r) (b : V) (i : Poles.Pair) :
    coordinateMap s.restᶜ (squares r b i) ∈ panelSpace.map (screen r b s.restᶜ) := by
  apply (Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).mp
  refine ⟨_,Submodule.subset_span ⟨i,rfl⟩,?_⟩
  funext j
  exact sumQuad_blend (sample r b) (slot i.val.1) (slot i.val.2) _

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.outside_square
#print axioms Rank41.Extra.Face.square_in
