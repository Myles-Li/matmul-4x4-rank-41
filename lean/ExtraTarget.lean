import ExtraParity

/-! # The quotient by the exceptional outputs -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Split
variable (s)

def marked : Submodule ℂ (Words 40) := supportedOff s.blockᶜ
def effects := s.marked.map (out r.F)
abbrev Result := Mat4 ⧸ s.effects

theorem marked_iff (w) : w ∈ s.marked ↔ w ∈ within s.k := by
  rw [marked,off_iff]
  constructor
  · intro h i hi
    exact h _ (Finset.mem_compl.mpr (mt (s.in_block _).mp hi))
  exact fun h i hi => h _ (mt (s.in_block i).mpr (Finset.mem_compl.mp hi))

theorem effect_dim (c : s.Circuit) : finrank ℂ s.effects + 1 = s.block.card := by
  have u : finrank ℂ s.marked = s.block.card := by
    exact Nat.add_left_cancel ((dim_off s.blockᶜ).trans s.block.card_compl_add_card.symm)
  have e : s.marked ⊓ LinearMap.ker (out r.F) = line s.k := by
    apply le_antisymm
    · exact fun w h => c.unique ((s.marked_iff w).mp h.1) h.2
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨(s.marked_iff _).mpr s.supported,((r.memS _).mp s.mem.1).1⟩
  have h := Twv.balance s.marked (out r.F)
  rw [u,e,show finrank ℂ (line s.k) = 1 from finrank_span_singleton s.nonzero] at h
  exact h

theorem result_dim (c : s.Circuit) : finrank ℂ s.Result + s.block.card = 17 := by
  rw [← s.effect_dim c,← add_assoc]
  have h := s.effects.finrank_quotient_add_finrank
  rw [dimM] at h
  exact congrArg (· + 1) h

def Z (B : r.pairSpace) := s.effects.mkQ.comp (syn r B)

theorem ignore (B : r.pairSpace) {w : Words 40} (m : w ∈ s.marked) : s.Z B w = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [syn_eq]
  refine ⟨_,(s.marked_iff _).mpr ?_,rfl⟩
  intro i hi
  rw [Pi.mul_apply,(s.marked_iff _).mp m i hi,zero_mul]

theorem discard (M : Mat4) : s.effects.mkQ (r.decode M s.k) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,(s.marked_iff _).mpr (s.scaled M),rfl⟩

theorem elementary {i : Fin 40} (m : i ∈ s.block) : r.F.output i ∈ s.effects := by
  refine ⟨Pi.single i 1,(off_iff _ _).mpr ?_,?_⟩
  · intro j hj
    exact Pi.single_eq_of_ne (by rintro rfl; exact Finset.mem_compl.mp hj m) _
  change ∑ j, (Pi.single i 1 : Words 40) j • r.F.output j = _
  simp [Pi.single_apply,ite_smul]

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.result_dim
#print axioms Rank41.Extra.Split.discard
