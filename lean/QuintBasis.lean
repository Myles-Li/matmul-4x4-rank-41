import QuintCompression

/-! # Two coordinates transverse to the common kernel -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


structure Independent (r s : Radial 40) (h k : V) : Prop extends Case r s where
  joint : (h,k) ∈ r.E
  left : h ∉ r.W
  right : ∀ t : ℂ, k - t • h ∉ r.W
  general : Outside (outputWalls r.F) r.y

def radical (D : Submodule ℂ Mat4) : Submodule ℂ V where
  carrier := {w | ∀ M ∈ D, M *ᵥ w = 0}
  zero_mem' := fun M _ => mulVec_zero M
  add_mem' := fun m n M b => by rw [mulVec_add,m M b,n M b,add_zero]
  smul_mem' := fun t _ m M b => by rw [mulVec_smul,m M b,smul_zero]

theorem Case.radical_eq (a : Case r s) (o : Outside (outputWalls r.F) r.y) :
    radical (fixedPart r) = r.W := by
  have l : r.W ≤ radical (fixedPart r) := fun _ m _ e => (a.rows (fixed_le r e) m).1
  have t : fixedPart r ≤ rowsIn (ann (radical (fixedPart r))) := by
    intro M e v
    exact ann_iff.mpr (fun w h => by rw [← dotProduct_mulVec,h M e,dotProduct_zero])
  have q := (a.five_tests o).trans ((Submodule.finrank_mono t).trans (row_ceiling _))
  change 5 ≤ 4 * finrank ℂ (ann (radical (fixedPart r))) at q
  have b := ann_dim (radical (fixedPart r))
  exact (Submodule.eq_of_le_of_finrank_le l (by rw [a.counts.1];omega)).symm

def form (h k : V) : V × V →ₗ[ℂ] Mat4 :=
  (colOuter h).comp (LinearMap.snd ℂ V V) - (colOuter k).comp (LinearMap.fst ℂ V V)

theorem form_eq (h k : V) (x : V × V) :
    form h k x = vecMulVec x.2 h - vecMulVec x.1 k := rfl

def center (r : Radial 40) (h k : V) := (orthMat (fixedPart r)).comap (form h k)

namespace Independent
variable {h k : V} (a : Independent r s h k)
include a

theorem apart {c d : ℂ} (m : d • h - c • k ∈ r.W) : c = 0 ∧ d = 0 := by
  have e : c = 0 := by
    by_contra v
    have p := r.W.smul_mem c⁻¹ (r.W.neg_mem m)
    rw [neg_sub,smul_sub,inv_smul_smul₀ v,smul_smul] at p
    exact a.right _ p
  rw [e,zero_smul,sub_zero] at m
  exact ⟨e,by_contra fun w => a.left ((r.W.smul_mem_iff w).mp m)⟩

theorem unique {x : V × V} (m : form h k x ∈ Block r) : x = 0 := by
  have u (z : V) : z ⬝ᵥ x.1 = 0 ∧ z ⬝ᵥ x.2 = 0 := by
    have g := m z
    rw [form_eq,vecMul_sub,vecMul_vecMulVec,vecMul_vecMulVec] at g
    exact a.apart g
  exact Prod.ext (dot_tests fun z => (u z).1) (dot_tests fun z => (u z).2)

theorem member : (r.x,r.p) ∈ center r h k := by
  apply (orthMat_iff _ _).mpr
  intro M m
  rw [form_eq,pairing_swap,map_sub,pairing_outer,pairing_outer]
  exact sub_eq_zero.mpr ((canonical r).edge a.front.cov a.joint
    (Submodule.mem_sup_left (fixed_le r m)))

end Independent

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.radical_eq
#print axioms Rank41.Radial.Quint.Independent.unique
#print axioms Rank41.Radial.Quint.Independent.member
