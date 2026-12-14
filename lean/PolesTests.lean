import PolesOdd
import DualMatrices
import SixPoints

/-! # Missing output tests and the visible physical rows -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {n : ℕ} {r : Radial n}


open scoped Classical
open Restriction Pencil

def hidden (r : Radial n) (u : r.pairSpace) :=
  Finset.univ.filter (fun i => word r u i = 0)

variable {u : r.pairSpace} {b : V}

theorem hidden_iff {i : Fin n} : i ∈ hidden r u ↔ word r u i = 0 := by
  simp [hidden]

theorem zero_read {i : Fin n} (h : i ∈ hidden r u) (a : i ∉ r.I) :
    r.F.right i u.val = 0 :=
  (mul_eq_zero.mp (hidden_iff.mp h)).resolve_left (r.active_nonzero _ a)

theorem syn_single (u : r.pairSpace) (i : Fin n) :
    syn r u (Pi.single i 1) = word r u i • r.F.output i := by
  rw [syn_eq]
  change ∑ j, ((Pi.single i 1 : Words n) * word r u) j • r.F.output j = _
  simp [Pi.single_apply,ite_mul,ite_smul]

theorem orth_syn (u : r.pairSpace) :
    orthMat (LinearMap.range (syn r u)) = testsOn r.F (hidden r u) := by
  ext C
  rw [orthMat_iff]
  constructor
  · intro h i hi
    have k := h _ ⟨Pi.single i 1,rfl⟩
    rw [syn_single,map_smul,pairing_swap,smul_eq_mul] at k
    exact (mul_eq_zero.mp k).resolve_left (fun z => hi (hidden_iff.mpr z))
  rintro h _ ⟨w,rfl⟩
  rw [syn_eq,r.pair_out]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ hidden r u
  · rw [Pi.mul_apply,hidden_iff.mp hi,mul_zero,zero_mul]
  rw [h i hi,mul_zero]

theorem syn_dim (u : r.pairSpace) :
    rk (syn r u) + finrank ℂ (testsOn r.F (hidden r u)) = 16 := by
  rw [← orth_syn]
  exact orthMat_dim _

theorem syn_test {C : Mat4} (h : C ∈ testsOn r.F (hidden r u)) (w : Words n) :
    pairing C (syn r u w) = 0 := by
  rw [← orth_syn,orthMat_iff] at h
  exact h _ ⟨_,rfl⟩

namespace Contact
variable (p : Contact r b u)
include p

theorem field (w a : V) (x : T) :
    syn r u (read r (r.surface w a) * read r (r.panel b x)) =
      vecMulVec a (vecMul w (r.physical b u x)) := by
  rw [syn_eq,mul_assoc,p.read_shot,read_scale,← (physical_at p.physical _).2]
  change r.decode _ _ = _
  rw [r.decode_x _ (r.surface_off p.cov _ _),r.surface_mul _ _ _
    (physical_at p.physical _).1]

theorem missing_row {C : Mat4} (h : C ∈ testsOn r.F (hidden r u)) (a : V) (x : T) :
    r.physical b u x *ᵥ vecMul a C = 0 := by
  apply dot_tests
  intro w
  have k := syn_test h (read r (r.surface w a) * read r (r.panel b x))
  rw [p.field,pairing_outer,dotProduct_mulVec,dotProduct_comm,← dotProduct_mulVec] at k
  exact k

end Contact

end Rank41.Poles

#print axioms Rank41.Poles.syn_dim
#print axioms Rank41.Poles.Contact.missing_row

