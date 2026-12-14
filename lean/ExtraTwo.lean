import ExtraSupported

/-! # Only one or two relations can remain -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

theorem Point.faithful_weight (p : Point r s b) (m : B ∈ r.onPlane b) (nb : B ≠ 0) :
    finrank ℂ ((outsideQuads s b).map (weighted r b B)) = finrank ℂ (outsideQuads s b) := by
  have h := Twv.balance (blends ⊤) (weighted r b B)
  rw [p.embed m nb] at h
  have u : blends ⊤ ⊓ LinearMap.ker (weighted r b B) = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.add_left_cancel (h.trans (Nat.add_zero _).symm))
  have k : outsideQuads s b ⊓ LinearMap.ker (weighted r b B) = ⊥ :=
    bot_unique ((show outsideQuads s b ⊓ LinearMap.ker (weighted r b B) ≤
      blends ⊤ ⊓ LinearMap.ker (weighted r b B) from
      fun Q m => ⟨in_panel Q m.1.1,m.2⟩).trans u.le)
  have t := Twv.balance (outsideQuads s b) (weighted r b B)
  rwa [k,finrank_bot,add_zero] at t

theorem Point.weight_cap (p : Point r s b) (m : B ∈ r.onPlane b) (nb : B ≠ 0)
    (c : s.Circuit) :
    finrank ℂ (outsideQuads s b) ≤ rk (s.K b) + 1 := by
  let W := (outsideQuads s b).map (weighted r b B)
  have sub : W ⊓ LinearMap.ker (out r.F) ≤ Extn.line s.k := by
    rintro _ ⟨⟨Q,h,rfl⟩,v⟩
    exact c.unique (supported_quad h) v
  rw [← p.faithful_weight m nb]
  exact (Twv.balance W (out r.F)).ge.trans (Nat.add_le_add
    (Submodule.finrank_mono (weighted_range p m))
    ((Submodule.finrank_mono sub).trans (line_le _)))

theorem Arc.relations (f : Arc s) (fp : Outside (flatWall r.F) r.y)
    (fq : Outside (fillWall r.F) r.y) (peak : Peak r f.b)
    (e : Eligible (entries r.A) (entries r.N)) :
    finrank ℂ (outsideQuads s f.b) = 1 ∨
      (finrank ℂ (outsideQuads s f.b) = 2 ∧ s.K f.b ≠ 0) := by
  have l : 0 < finrank ℂ (outsideQuads s f.b) :=
    Nat.pos_of_ne_zero fun k => f.necessary fp fq peak e (Submodule.finrank_eq_zero.mp k)
  have h := f.inf.weight_cap f.base f.nv f.trial.circuit
  have m := (f.trial.ready f.b).dim
  by_cases n : s.K f.b = 0
  · rw [n,rk,LinearMap.range_zero,finrank_bot] at h
    exact Or.inl (le_antisymm h l)
  exact or_iff_not_imp_left.mpr fun a => ⟨by omega,n⟩

end Rank41.Extra

#print axioms Rank41.Extra.Arc.relations
#print axioms Rank41.Extra.Point.weight_cap
