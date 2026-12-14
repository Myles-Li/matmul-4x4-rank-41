import ProperBlock
import BinaryMap

/-! # Row pairs carried by one column -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


def rowPairAt (z : V) : Submodule ℂ (V × V) where
  carrier := {w | send r.F r.X (vecMulVec z w.2) = send r.F r.P (vecMulVec z w.1)}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨u,a⟩ ⟨v,b⟩ h l
    simp only [Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,vecMulVec_add,map_add] at *
    rw [h,l]
  smul_mem' := by
    rintro c ⟨u,a⟩ h
    simp only [Set.mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,vecMulVec_smul,map_smul] at *
    rw [h]

theorem rowPairAt_iff {u v z} : (u,v) ∈ r.rowPairAt z ↔
    send r.F r.X (vecMulVec z v) = send r.F r.P (vecMulVec z u) := Iff.rfl

theorem first_component {z : V} (nz : z ≠ 0) {p} (h : p ∈ r.rowPairAt z)
    (ne : p ≠ 0) : p.1 ≠ 0 := by
  intro e
  have k := (r.rowPairAt_iff.mp h)
  rw [e,vecMulVec_zero,map_zero] at k
  have a := r.xinj (k.trans (map_zero _).symm)
  exact ne (Prod.ext e ((vecMulVec_eq_zero.mp a).resolve_left nz))

theorem row_pair_bound {z : V} (nz : z ≠ 0) :
    finrank ℂ (r.rowPairAt z) ≤ 3 := by
  by_contra! high
  let A := (LinearMap.fst ℂ V V).domRestrict (r.rowPairAt z)
  let B := (LinearMap.snd ℂ V V).domRestrict (r.rowPairAt z)
  have h := singular_member A B (by omega) (by rw [dimV]; omega)
  rcases h with ⟨w,ne,k⟩ | ⟨c,w,ne,k⟩
  · exact r.first_component nz w.property (fun p => ne (Subtype.ext p)) k
  have u := r.first_component nz w.property (fun p => ne (Subtype.ext p))
  have e := r.rowPairAt_iff.mp w.property
  change w.val.2 = c • w.val.1 at k
  rw [k,vecMulVec_smul,map_smul] at e
  exact no_scalar r.correct r.g.detects r.pure.independent _ (vecMulVec_ne_zero nz u) c e.symm

def shear (t : ℂ) : End ℂ (V × V) :=
  (LinearMap.fst ℂ V V + t • LinearMap.snd ℂ V V).prod (LinearMap.snd ℂ V V)

theorem shear_apply (t : ℂ) (p : V × V) : shear t p = (p.1 + t • p.2,p.2) := rfl

theorem shear_cancel (t : ℂ) (p : V × V) : shear (-t) (shear t p) = p := by
  simp [shear_apply]

theorem shear_inj (t : ℂ) : Function.Injective (shear t) :=
  Function.LeftInverse.injective (show Function.LeftInverse (shear (-t)) (shear t) from shear_cancel t)

theorem Turn.row_map {r s : Radial n} {t : ℂ} (k : r.Turn s t) (z : V) :
    (r.rowPairAt z).map (shear t) ≤ s.rowPairAt z := by
  rintro _ ⟨⟨u,v⟩,h,rfl⟩
  rw [shear_apply,rowPairAt_iff,vecMulVec_add,vecMulVec_smul]
  exact k.forward (r.rowPairAt_iff.mp h)

theorem dim_shear (t : ℂ) (U : Submodule ℂ (V × V)) :
    finrank ℂ (U.map (shear t)) = finrank ℂ U := by
  rw [← LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj (fun _ _ h => Subtype.ext (shear_inj t h))

theorem Turn.enough {r s : Radial n} {t : ℂ} (k : r.Turn s t) (z : V) :
    finrank ℂ (r.rowPairAt z) ≤ finrank ℂ (s.rowPairAt z) := by
  have b := Submodule.finrank_mono (k.row_map z)
  rwa [dim_shear] at b

end Rank41.Radial

#print axioms Rank41.Radial.row_pair_bound
#print axioms Rank41.Radial.Turn.enough
