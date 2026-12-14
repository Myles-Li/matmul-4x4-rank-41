import ExtraCharge

/-! # The cost of a common missed set split into two pieces -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
variable {C : r.pairSpace}

def Near (r : Radial 40) (b : V) :=
  finrank ℂ (panelSpace ⊓ LinearMap.ker (sumQuad (sample r b)) : Submodule ℂ Quad) ≤ 1

theorem charge_bound (a : Near r b) {U : Finset (Fin 40)} (cover : batch r B C ⊆ J ∪ U) :
    finrank ℂ (gaps r b B C) ≤ 1 + (charge r b J + charge r b U) := by
  let G := gaps r b B C
  let L := (screen r b J).prod (screen r b U)
  have ker : G ⊓ LinearMap.ker L ≤
      panelSpace ⊓ LinearMap.ker (sumQuad (sample r b)) := by
    rintro X ⟨⟨m,h⟩,z⟩
    refine ⟨m,LinearMap.mem_ker.mpr ?_⟩
    funext i
    by_cases v : i ∈ batch r B C
    · rcases Finset.mem_union.mp (cover v) with q|q
      · exact congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp z)) ⟨i,q⟩
      exact congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp z)) ⟨i,q⟩
    exact congrFun (LinearMap.mem_ker.mp h) ⟨i,Finset.mem_compl.mpr v⟩
  have m : G.map L ≤ (panelSpace.map (screen r b J)).prod (panelSpace.map (screen r b U)) := by
    rintro _ ⟨X,h,rfl⟩
    exact ⟨⟨_,h.1,rfl⟩,⟨_,h.1,rfl⟩⟩
  have u := Submodule.finrank_mono m
  let S := panelSpace.map (screen r b J)
  let T := panelSpace.map (screen r b U)
  let e : (S.prod T) ≃ₗ[ℂ] (S × T) :=
    { toFun := fun w => (⟨w.val.1,w.property.1⟩,⟨w.val.2,w.property.2⟩)
      invFun := fun w => ⟨(w.1.val,w.2.val),w.1.property,w.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq,finrank_prod] at u
  exact (Twv.balance G L).ge.trans ((add_comm _ _).le.trans
    (Nat.add_le_add ((Submodule.finrank_mono ker).trans a) u))

theorem cost_one (a : Near r b) :
    finrank ℂ (gaps r b B C) ≤ 1 + charge r b (batch r B C) := by
  have h := charge_bound (B := B) (C := C) a (J := batch r B C) (U := ∅) (by rw [Finset.union_empty])
  have k := (screen_cap (r := r) (b := b) (J := ∅))
  rw [Finset.card_empty] at k
  rwa [Nat.eq_zero_of_le_zero k,add_zero] at h

end Rank41.Extra

#print axioms Rank41.Extra.cost_one
#print axioms Rank41.Extra.charge_bound
