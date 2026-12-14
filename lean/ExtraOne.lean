import ExtraClear

/-! # Generic uniqueness and faithfulness with one extra word -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

variable {n : ℕ} {r : Radial n} {b : V} {B : r.pairSpace} {w : Words n}


theorem conflict {a : Fin n → Extn.Form} {u v : Words n}
    (f : LinearPencil.Free (diagonal a u) (diagonal a v))
    (m : localRelations a u = ⊥) {D : Submodule ℂ (Words n)}
    (h : LinearMap.range (diagonal a u) ⊔ LinearMap.range (diagonal a v) ≤ D)
    (size : finrank ℂ D ≤ 10) : False := by
  obtain ⟨_,⟨j⟩⟩ := meeting f (by rw [m,finrank_bot]; decide) h size
  have e : determinant j.P j.L ∈ localRelations a u :=
    ⟨sym_minor _ _ _ _,fun i hi => matched_minor (j.eq e₁) (j.eq e₂) (Or.inl hi)⟩
  rw [m,Submodule.mem_bot] at e
  exact determinant_ne j.free e

namespace Split
variable (s : Split r)

theorem first_one (g : r.Covered) (h : s.Ready) (nrm : r.Normal b)
    (big : finrank ℂ r.E < finrank ℂ r.pairSpace) (sq : AllSquares r b) :
    finrank ℂ (r.onPlane b) = 1 := by
  have u := r.dim_onPlane b
  obtain ⟨U,hu,nu,all⟩ := r.full_pattern (r.onPlane b) (by omega)
  have m : localRelations (reads r b) (rightWord r U) = ⊥ := by
    apply bot_unique
    intro Q e
    rw [Submodule.mem_bot]
    apply sq Q e.1
    intro B hb i hi
    exact e.2 i (mt (all B hb i) hi)
  have eq : r.onPlane b = line U := by
    apply le_antisymm _ ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
    intro W hw
    by_contra ne
    have f := free_shot nrm nu ne
    rw [← diagonal_shot r b U,← diagonal_shot r b W] at f
    apply conflict f m (D := r.thin b ⊔ line s.k)
    · rw [diagonal_shot,diagonal_shot]
      exact sup_le (s.thin_sum g h hu) (s.thin_sum g h hw)
    · have d := ((r.thin b).finrank_add_le_finrank_add_finrank (line s.k)).trans
        (Nat.add_le_add (r.dim_thin nrm.1).le (line_le s.k))
      exact d.trans (by decide)
  rw [eq]
  exact finrank_span_singleton nu

theorem single (a : s.Away b) (g : r.Covered) (fb : FreeRow r.y b)
    (m : B ∈ r.onPlane b) (nb : B ≠ 0) (d : finrank ℂ (r.onPlane b) = 1) :
    Function.Injective (s.H b B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  apply s.avoids_zero g a fb
  intro W hw
  have h : line B = r.onPlane b :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
      (d.le.trans (finrank_span_singleton nb).ge)
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (h.ge hw)
  change s.body (send r.F (r.panel b t) (c • B.val)) = 0
  rw [map_smul,map_smul,show s.body (send r.F (r.panel b t) B.val) = 0 from ht,smul_zero]

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.first_one
#print axioms Rank41.Extra.Split.single
