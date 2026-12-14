import PolesWeights

/-! # Prescribing differences of normalized first readings -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {r : Radial 40}


open Pencil
variable {s : Finset (Fin 40)}

namespace Row
variable (p : Row r s) (g : r.Covered) (e : Eligible (entries r.A) (entries r.N))
    (four : s.card = 4)
include g e four

theorem cX : p.c ⬝ᵥ r.x ≠ 0 := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  let j : ↥s := ⟨i,hi⟩
  intro z
  have h := p.vanishes g e four r.X (fun _ a => a)
    (by rw [vecMul_vecMulVec,z,zero_smul]) j
  rw [read_at,div_self (r.active_nonzero _ (p.active j))] at h
  exact one_ne_zero h

theorem prescribe {d : Fin 4} (nd : p.c d ≠ 0) (w : ↥s → ℂ) :
    ∃ (y : V) (a : ℂ), ∀ i : ↥s, measure r d i y = w i + a := by
  obtain ⟨M,h⟩ := p.score_onto g e four w
  let z : V := Pi.single d 1
  let y := (p.c d)⁻¹ • vecMul p.c (r.adjust M)
  let t := r.A (vecMulVec z y) * (p.c ⬝ᵥ r.d) + r.N (vecMulVec z y) * (p.c ⬝ᵥ r.e)
  let a := -t / (p.c ⬝ᵥ r.x)
  have k : vecMul p.c (r.surface y z) = vecMul p.c (r.adjust M) + a • vecMul p.c r.X := by
    have l : p.c ⬝ᵥ z = p.c d := by simp [z]
    have b : a * (p.c ⬝ᵥ r.x) = -t := div_mul_cancel₀ _ (p.cX g e four)
    rw [r.surface_apply,r.adjust_eq,vecMul_sub,vecMul_sub,vecMul_smul,vecMul_smul,
      vecMul_vecMulVec,vecMul_vecMulVec,vecMul_vecMulVec,vecMul_vecMulVec,l,
      smul_smul,smul_smul,smul_smul,smul_smul,b,neg_smul,mul_inv_cancel₀ nd,one_smul]
    unfold t
    rw [add_smul]
    abel
  let T := r.surface y z - (r.adjust M + a • r.X)
  have hT : Respects r.F r.X T := by
    intro i hi
    unfold T
    rw [map_sub,map_add,map_smul,r.surface_off g _ _ i hi,
      g _ (r.adjust_A M) (r.adjust_N M) i hi,hi,smul_zero,add_zero,sub_zero]
  have cT : vecMul p.c T = 0 := by
    unfold T
    rw [vecMul_sub,vecMul_add,vecMul_smul,k,sub_self]
  refine ⟨y,a,fun i => ?_⟩
  have b := p.vanishes g e four T hT cT i
  have u : read r (r.adjust M) i = w i := congrFun h i
  have x : read r r.X i = 1 := (read_at _ _).trans (div_self (r.active_nonzero _ (p.active i)))
  unfold T at b
  rw [map_sub,map_add,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    x,u,mul_one,sub_eq_zero] at b
  exact b

end Row

end Rank41.Poles

#print axioms Rank41.Poles.Row.prescribe

