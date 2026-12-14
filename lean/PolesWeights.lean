import PolesTotal

/-! # Normalized first readings of four selected labels -/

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

theorem rows_onto {w : V} (h : p.v ⬝ᵥ w = 1) : Function.Surjective (p.rows w) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [dimV,finrank_pi,Fintype.card_coe,four])).mp (p.inject g e h)

theorem weight_ne (i : ↥s) : p.weight i ≠ 0 := by
  obtain ⟨w,hw⟩ := normalized_dot p.nv
  obtain ⟨z,hz⟩ := p.rows_onto g e four hw (Pi.single i 1)
  have k := congrFun hz i
  rw [rows_at,Pi.single_eq_same] at k
  exact fun t => zero_ne_one (by rw [t,zero_mul] at k; exact k)

theorem vanishes (M : Mat4) (m : Respects r.F r.X M) (h : vecMul p.c M = 0)
    (i : ↥s) : read r M i = 0 := by
  obtain ⟨w,hw⟩ := normalized_dot p.nv
  obtain ⟨z,t⟩ := p.rows_onto g e four hw (Pi.single i 1)
  have id := test_pairing (show p.C ∈ tests r (group r p.v) by rw [← p.eq]; exact p.test)
    m (vecMulVec z w)
  rw [pairing_swap,C,pairing_outer,mul_vecMulVec,outer_apply,dotProduct_comm w p.v,hw,
    one_smul,dotProduct_mulVec,h,zero_dotProduct] at id
  have eq : (0 : ℂ) = ∑ j : ↥s, r.F.left j M * p.rows w z j := by
    simp only [rows_at,mul_comm (p.weight _),← mul_assoc]
    cases p with
    | mk v c nv nc eq test => subst s; exact id
  rw [t] at eq
  have z' : r.F.left i M = 0 := by simpa [Pi.single_apply] using eq.symm
  rw [read_at,z',zero_div]

def score (r : Radial 40) (s : Finset (Fin 40)) : Mat4 →ₗ[ℂ] ↥s → ℂ :=
  (coordinateMap s).comp ((read r).comp r.adjust)

include p in
theorem score_onto : Function.Surjective (score r s) := by
  have h : rk ((atRow p.c).comp r.adjust) ≤ rk (score r s) := by
    apply rk_mono
    intro M k
    change vecMul p.c (r.adjust M) = 0
    apply dot_tests
    intro z
    obtain ⟨w,hw⟩ := normalized_dot p.nv
    rw [dotProduct_comm,p.main g M z w hw]
    apply Finset.sum_eq_zero
    intro i _
    have v : read r (r.adjust M) i = 0 := congrFun k i
    rw [read_at,div_eq_zero_iff] at v
    rw [v.resolve_right (r.active_nonzero i (p.active i)),zero_mul,zero_mul]
  rw [rk,LinearMap.range_eq_top.mpr (r.eligible_slice e p.nc),finrank_top,dimV] at h
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top,finrank_pi,Fintype.card_coe,four]
  exact h

end Row

end Rank41.Poles

#print axioms Rank41.Poles.Row.weight_ne
#print axioms Rank41.Poles.Row.score_onto

