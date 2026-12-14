import PolesLoss
import AnchorSlice

/-! # Counting the active labels on a missing row -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open Pencil Restriction
open scoped Classical

structure Row (r : Radial n) (s : Finset (Fin n)) where
  v : V
  c : V
  nv : v ≠ 0
  nc : c ≠ 0
  eq : s = group r v
  test : vecMulVec c v ∈ tests r s

namespace Row
variable {s t : Finset (Fin n)} (p : Row r s)

def C := vecMulVec p.c p.v
def weight (i : Fin n) := pairing (r.F.output i) p.C
theorem nonzero : p.C ≠ 0 := vecMulVec_ne_zero p.nc p.nv
include p in
theorem active (i : ↥s) : i.val ∉ r.I := (mem_group.mp ((Finset.ext_iff.mp p.eq i.val).mp i.property)).1
theorem along (i : ↥s) : Along (r.F.right i) p.v := (mem_group.mp ((Finset.ext_iff.mp p.eq i.val).mp i.property)).2.2

theorem main (g : r.Covered) (M : Mat4) (z w : V) (hw : p.v ⬝ᵥ w = 1) :
    vecMul p.c (r.adjust M) ⬝ᵥ z =
    ∑ i : ↥s, r.F.left i (r.adjust M) * r.F.right i (vecMulVec z w) * p.weight i := by
  have h : p.C ∈ tests r (group r p.v) := by rw [← p.eq]; exact p.test
  have m := test_pairing h (g _ (r.adjust_A M) (r.adjust_N M)) (vecMulVec z w)
  rw [pairing_swap,C,pairing_outer,mul_vecMulVec,outer_apply,dotProduct_comm w p.v,hw,one_smul,
    dotProduct_mulVec] at m
  cases p with
  | mk v c nv nc eq t =>
    subst s
    exact m

def rows (w : V) : V →ₗ[ℂ] (↥s → ℂ) :=
  LinearMap.pi fun i : ↥s => p.weight i • (r.F.right i).comp (colOuter w)

theorem rows_at (w z : V) (i : ↥s) :
    p.rows w z i = p.weight i * r.F.right i (vecMulVec z w) := rfl

theorem inject (g : r.Covered) (e : Eligible (entries r.A) (entries r.N))
    {w : V} (hw : p.v ⬝ᵥ w = 1) : Function.Injective (p.rows w) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z h
  apply dot_tests
  intro c
  obtain ⟨M,m⟩ := r.eligible_slice e p.nc c
  rw [← show vecMul p.c (r.adjust M) = c from m,p.main g M z w hw]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_assoc,mul_comm (r.F.right _ _),← p.rows_at,h,Pi.zero_apply,mul_zero]

theorem four (g : r.Covered) (e : Eligible (entries r.A) (entries r.N)) (p : Row r s) :
    4 ≤ s.card := by
  obtain ⟨w,hw⟩ := normalized_dot p.nv
  have l := LinearMap.finrank_le_finrank_of_injective (p.inject g e hw)
  rwa [dimV,finrank_pi,Fintype.card_coe] at l

end Row

end Rank41.Poles

#print axioms Rank41.Poles.Row.inject
#print axioms Rank41.Poles.Row.four

