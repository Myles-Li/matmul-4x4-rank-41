import HorizontalActive

/-! # The four-dimensional restriction cannot have just two row directions -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


variable {F : Square ℂ (Fin 40)} {s : Finset (Fin 40)}

theorem at_least_one (p : W ≤ columnsIn D) (m : finrank ℂ D = 2) (n : finrank ℂ W = 4)
    (q : W ≤ rowsIn B) (k : finrank ℂ B = 3) {x : V} (e : x ∈ D) (a : x ≠ 0) :
    0 < finrank ℂ (fiber W x) := by
  let L := (rowOuter x).domRestrict B
  have i : Function.Injective L := (injective_iff_map_eq_zero _).mpr fun u h =>
    Subtype.ext ((vecMulVec_eq_zero.mp h).resolve_left a)
  have l : LinearMap.range L ≤ columnsIn D ⊓ rowsIn B := by
    rintro _ ⟨u,rfl⟩
    exact ⟨outer_columns e _,outer_rows _ u.property⟩
  have h := block_bound D B (W ⊔ LinearMap.range L) (sup_le p (l.trans inf_le_left))
    (sup_le q (l.trans inf_le_right))
  have b := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.range L)
  rw [LinearMap.finrank_range_of_inj i,k,n] at b
  rw [m,k] at h
  apply positive_sub
  intro z
  have y : W ⊓ LinearMap.range L = ⊥ := by
    apply bot_unique
    rintro _ ⟨r,u,rfl⟩
    have v : u.val ∈ fiber W x := r
    rw [z,Submodule.mem_bot] at v
    change vecMulVec x u.val = 0
    rw [v,vecMulVec_zero]
  rw [y,finrank_bot] at b
  omega

theorem flip_short (h : Correct F) (u : s.card ≤ 16) (z : W ≤ freeInputs F sᶜ)
    (n : finrank ℂ W = 4) (k : finrank ℂ (carrier W) = 3) (q : W ≤ rowsIn D)
    (m : finrank ℂ D = 2) : False := by
  let G := (reflect F.transpose).transpose
  let U := W.map trMat
  have c : Correct G := transpose_correct (reflect_correct _ (transpose_correct h))
  have a : U ≤ freeInputs G sᶜ := by
    rintro _ ⟨M,p,rfl⟩ i j
    change F.right i M.transpose.transpose = 0
    rw [transpose_transpose];exact z p i j
  have r : CorrectOn (retain G s) U := fun _ j _ =>
    retain_eval _ c _ _ _ fun i o => Or.inr (a j i (Finset.mem_compl.mpr o))
  have l : U ≤ columnsIn D := by
    rintro _ ⟨M,p,rfl⟩ y
    change M.transpose *ᵥ y ∈ D
    rw [mulVec_transpose]
    exact q p y
  have v : U ≤ rowsIn (carrier W) := by
    rintro _ ⟨M,p,rfl⟩ y
    change vecMul y M.transpose ∈ _
    rw [vecMul_transpose];exact all_columns W p _
  have b : U.map trMat = W := by
    change (W.map trMat).map trMat = W
    apply Submodule.eq_of_le_of_finrank_le _ (by rw [tr_dim,tr_dim])
    rintro _ ⟨_,⟨M,p,rfl⟩,rfl⟩
    exact p
  obtain ⟨x,d,g,j⟩ := regular (retain G s) D U (by omega)
  obtain ⟨y,p⟩ := j (at_least_one l m ((tr_dim W).trans n) v k d g)
  exact eight c a u r m l (by rw [b,k]) p

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.flip_short
