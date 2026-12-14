import ExtraOmit

/-! # Twenty independent projected columns of total degree twenty-six -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
namespace Omit
variable (o : Omit s b)

abbrev Kept := {i : Poles.Pair // i ≠ o.index}

theorem card : Fintype.card o.Kept = 20 := by
  have h := Fintype.card_subtype_compl (fun i : Poles.Pair => i = o.index)
  rw [pair_card] at h
  simpa using h

theorem total : ∑ i : o.Kept, price i.val = 26 := by
  have e := Finset.sum_erase_add _ price (Finset.mem_univ o.index)
  rw [o.cost,show ∑ i, price i = 28 from wt_sum] at e
  have k := Finset.sum_subtype (F := inferInstanceAs (Fintype o.Kept)) (Finset.univ.erase o.index)
    (fun i => (show i ∈ Finset.univ.erase o.index ↔ i ≠ o.index by simp)) price
  rw [k] at e
  exact Nat.add_right_cancel (show _ + 2 = 26 + 2 from e)

theorem twenty : LinearIndependent ℂ
    (fun i : o.Kept => coordinateMap s.restᶜ (squares r b i.val)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  have k : ∑ i : o.Kept, c i • term i.val ∈ outsideQuads s b := by
    refine ⟨Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val,rfl⟩)),LinearMap.mem_ker.mpr ?_⟩
    rw [map_sum]
    have u (p : Poles.Pair) : screen r b s.restᶜ (term p) =
        (2 : ℂ) • coordinateMap s.restᶜ (squares r b p) := by
      funext i
      exact sumQuad_blend (sample r b) (slot p.val.1) (slot p.val.2) _
    simp_rw [map_smul,u,smul_comm (c _) (2 : ℂ)]
    rw [← Finset.smul_sum,h,smul_zero]
  have z := o.check _ k (by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul,o.kills _ i.property,smul_zero])
  exact Fintype.linearIndependent_iff.mp
    (independent_terms.comp (fun i : o.Kept => i.val) Subtype.val_injective) c z

end Omit

end Rank41.Extra

#print axioms Rank41.Extra.Omit.twenty
#print axioms Rank41.Extra.Omit.total
#print axioms Rank41.Extra.Omit.card
