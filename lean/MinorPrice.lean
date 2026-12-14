import MinorGaps

/-! # The quadratic cost of a jump -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter


open Extn Poles
variable {r : Radial 40} {b : V} {B C : r.pairSpace}

theorem price_raw (g : r.Covered)
    (f : LinearPencil.Free (r.shot b B) (r.shot b C)) (d : ℕ)
    (size : finrank ℂ (joint r b B C) + d ≤ 12) :
    pairs d ≤ finrank ℂ (gaps r b B C) := by
  let F := r.shot b B
  let G := r.shot b C
  let L := F.coprod (-G)
  let K := LinearMap.ker L
  let A := (LinearMap.fst ℂ T T).domRestrict K
  let Z := (LinearMap.snd ℂ T T).domRestrict K
  have eq (x : K) : F (A x) = G (Z x) :=
    sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact x.property)
  have ip : Function.Injective A := fun x y h =>
    Subtype.ext (Prod.ext h (f.right ((eq x).symm.trans ((congrArg F h).trans (eq y)))))
  have iq : Function.Injective Z := fun x y h =>
    Subtype.ext (Prod.ext (f.left ((eq x).trans ((congrArg G h).trans (eq y).symm))) h)
  have sep (x : K) (t : ℂ) (h : Z x = t • A x) : x = 0 := by
    by_cases nt : t = 0
    · apply iq
      rw [h,nt,zero_smul,map_zero]
    have v := eq x
    rw [h,map_smul] at v
    apply ip
    rw [map_zero]
    exact f.apart t⁻¹ _ (show G (A x) = t⁻¹ • F (A x) by rw [v,inv_smul_smul₀ nt])
  have low : LinearMap.range L ≤ LinearMap.range F ⊔ LinearMap.range G := by
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact Submodule.add_mem_sup ⟨x,rfl⟩ ⟨-y,map_neg G y⟩
  have t := L.finrank_range_add_finrank_ker
  rw [finrank_prod,dimT] at t
  change _ + finrank ℂ K = _ at t
  have cap : finrank ℂ (LinearMap.range L) ≤ finrank ℂ (joint r b B C) :=
    Submodule.finrank_mono low
  have pf : LinearPencil.Free A Z := ⟨ip,iq,fun t x => sep x t⟩
  exact count d pf (by omega) _ (fun x y => gap_minor g (eq x) (eq y))

theorem price (g : r.Covered) (l : LinearIndependent ℂ (squares r b))
    (f : LinearPencil.Free (r.shot b B) (r.shot b C)) (d : ℕ)
    (size : finrank ℂ (joint r b B C) + d ≤ 12) :
    pairs d ≤ (batch r B C).card :=
  (price_raw g f d size).trans (gap_cost l _ _)

end Rank41.Minor

#print axioms Rank41.Minor.price
