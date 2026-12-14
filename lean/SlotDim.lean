import OrdinaryLimit

/-! # One remaining non-ordinary response -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Motion


variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

theorem slot_dim (L : X →ₗ[ℂ] Words n) (h : LinearMap.range L ≤ r.simult) :
    finrank ℂ X + finrank ℂ r.layer ≤
      finrank ℂ r.simult + finrank ℂ (r.layer.comap L) := by
  let P := L.coprod (-r.layer.subtype)
  let K := LinearMap.ker P
  have e (x : K) : L x.val.1 = x.val.2.val :=
    sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact x.property)
  let Q := ((LinearMap.fst ℂ X r.layer).domRestrict K).codRestrict (r.layer.comap L)
    (fun x => show L x.val.1 ∈ r.layer from (e x).symm ▸ x.val.2.property)
  have inj : Function.Injective Q := by
    intro x y a
    have he : x.val.1 = y.val.1 := congrArg Subtype.val a
    exact Subtype.ext (Prod.ext he (Subtype.ext (by rw [← e,← e,he])))
  have b := LinearMap.finrank_le_finrank_of_injective inj
  have s : LinearMap.range P ≤ r.simult := by
    rintro _ ⟨⟨x,w⟩,rfl⟩
    exact r.simult.add_mem (h ⟨_,rfl⟩) (r.simult.neg_mem (r.layer_sub w.property))
  have z := P.finrank_range_add_finrank_ker
  rw [finrank_prod] at z
  exact z.symm.le.trans (Nat.add_le_add (Submodule.finrank_mono s) b)

theorem slot_pick (A D : Submodule ℂ X) (L : A →ₗ[ℂ] Words n)
    (h : LinearMap.range L ≤ r.simult)
    (large : finrank ℂ D + finrank ℂ r.simult < finrank ℂ A + finrank ℂ r.layer) :
    ∃ B : A, B.val ∉ D ∧ L B ∈ r.layer := by
  have a := r.slot_dim L h
  by_contra c
  have k : (r.layer.comap L).map A.subtype ≤ D := by
    rintro _ ⟨B,hB,rfl⟩
    by_contra ne
    exact c ⟨B,ne,hB⟩
  have le := Submodule.finrank_mono k
  rw [Submodule.finrank_map_subtype_eq] at le
  omega

theorem at_slot (g : r.Covered) {b : V}
    (large : finrank ℂ (r.ordinary b) + finrank ℂ r.simult <
      finrank ℂ (r.onPlane b) + finrank ℂ r.layer) (t : T) :
    ∃ B ∈ r.onPlane b, B ∉ r.ordinary b ∧ r.shot b B t ∈ r.layer := by
  let L := (r.fan b t).domRestrict (r.onPlane b)
  have h : LinearMap.range L ≤ r.simult := by
    rintro _ ⟨B,rfl⟩
    change r.shot b B.val t ∈ r.simult
    exact r.shot_simult g B.property ⟨t,rfl⟩
  obtain ⟨B,ne,hB⟩ := r.slot_pick (r.onPlane b) (r.ordinary b) L h large
  exact ⟨B.val,B.property,ne,hB⟩

theorem slot_zero (g : r.Covered) (small : finrank ℂ r.simult ≤ finrank ℂ r.layer + 2)
    {b : V} {B : r.pairSpace} (h : B ∈ r.onPlane b) {t : T} (m : r.shot b B t ∈ r.layer) :
    r.signal b (r.shot b B t) = 0 := by
  by_contra ne
  have low := r.slot_dim _ (r.shot_simult g h)
  rw [dimT] at low
  have high : finrank ℂ (r.layer.comap (r.shot b B)) ≤ 3 := by
    apply small_tail _ (a := t.1)
    intro u hu
    apply column_ray (v := r.signal b (r.shot b B u)) _ ne
    rw [← r.read_layer m,← r.read_layer (show r.shot b B u ∈ r.layer from hu),
      shot_apply,shot_apply,decode_exchange]
  omega

end Rank41.Radial

#print axioms Rank41.Radial.slot_dim
#print axioms Rank41.Radial.at_slot
#print axioms Rank41.Radial.slot_zero
