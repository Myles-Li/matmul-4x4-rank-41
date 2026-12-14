import ExtraEverywhere

/-! # Synthesis using only the remaining coordinates -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor
namespace Split
variable (s : Split r)

def expand : (↥(s.restᶜ) → ℂ) →ₗ[ℂ] Words 40 :=
  LinearMap.pi fun i => if h : i ∈ s.restᶜ then LinearMap.proj ⟨i,h⟩ else 0

theorem expand_id {w : Words 40} (m : w ∈ supportedOff s.rest) :
    s.expand (coordinateMap s.restᶜ w) = w := by
  funext i
  by_cases k : i ∈ s.restᶜ
  · rw [expand,LinearMap.pi_apply,dif_pos k]; rfl
  have a : i ∈ s.rest := not_not.mp (mt Finset.mem_compl.mpr k)
  rw [expand,LinearMap.pi_apply,dif_neg k]
  exact ((Rank41.off_iff _ _).mp m i a).symm

def restrictedSyn (B : r.pairSpace) := (syn r B).comp s.expand

theorem restricted_eq {w : Words 40} (m : w ∈ supportedOff s.rest) :
    s.restrictedSyn B (coordinateMap s.restᶜ w) = syn r B w := by
  rw [restrictedSyn,LinearMap.comp_apply,s.expand_id m]

theorem product_off {M N : Mat4} (h : M ∈ untouched r s.rest ∨ N ∈ untouched r s.rest) :
    read r M * read r N ∈ supportedOff s.rest := by
  apply (Rank41.off_iff _ _).mpr
  intro i k
  rw [Pi.mul_apply,read_at,read_at]
  rcases h with h|h
  · rw [show r.F.left i M = 0 from congrFun (LinearMap.mem_ker.mp h) ⟨i,k⟩,zero_div,zero_mul]
  rw [show r.F.left i N = 0 from congrFun (LinearMap.mem_ker.mp h) ⟨i,k⟩,zero_div,mul_zero]

theorem exact_product (g : r.Covered) (m : B ∈ r.onPlane b) {M : Mat4}
    (ok : Respects r.F r.X M) (x : T)
    (z : s.coefficient b B x = 0 ∨ M ∈ untouched r s.rest) :
    syn r B (read r M * read r (r.panel b x)) = M * s.H b B x := by
  rw [syn_eq,mul_assoc,shot_eq g,read_scale,← s.H_eq g m]
  change r.decode M (_ + _) = _
  rw [map_add,map_smul,r.decode_x _ ok]
  rcases z with z|z
  · rw [z,zero_smul,add_zero]
  have h : r.scale M s.k = 0 := by
    funext i
    rw [scale_apply]
    by_cases n : i ∈ s.block
    · rw [show r.F.left i M = 0 from congrFun (LinearMap.mem_ker.mp z)
        ⟨i,Finset.mem_union_right _ n⟩,zero_div,zero_mul]; rfl
    rw [not_ne_iff.mp (mt (s.in_block _).mpr n),mul_zero]; rfl
  rw [show r.decode M s.k = 0 from by change out r.F (r.scale M s.k) = 0; rw [h,map_zero],smul_zero,add_zero]

end Split

end Rank41.Extra

#print axioms Rank41.Extra.Split.exact_product
#print axioms Rank41.Extra.Split.restricted_eq
