import TwvFormula
import AnchorSlice
import DualMatrices

/-! # The first slot and its annihilator -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


open Pencil

abbrev firstSlot (r : Radial n) := LinearMap.ker (r.A.prod r.N)

theorem first_iff {M : Mat4} : M ∈ firstSlot r ↔ r.A M = 0 ∧ r.N M = 0 :=
  ⟨fun e => Prod.mk.inj (show (r.A M,r.N M) = (0,0) from e),
    fun e => Prod.ext e.1 e.2⟩

theorem first_dim (r : Radial n) : finrank ℂ (firstSlot r) = 14 := by
  have su : Function.Surjective (r.A.prod r.N) := by
    rintro ⟨a,b⟩
    refine ⟨a • vecMulVec r.d r.y + b • vecMulVec r.e r.y,Prod.ext ?_ ?_⟩
    · change r.A _ = a
      rw [map_add,map_smul,map_smul,show r.A _ = 1 from r.g.ad,show r.A _ = 0 from r.g.ae]
      simp
    · change r.N _ = b
      rw [map_add,map_smul,map_smul,show r.N _ = 0 from r.g.nd,show r.N _ = 1 from r.g.ne]
      simp
  have h := (r.A.prod r.N).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr su,finrank_top,finrank_prod,finrank_self,dimM] at h
  unfold firstSlot
  omega

theorem first_clean (e : Eligible (entries r.A) (entries r.N)) {X : Mat4}
    (h : X ∈ orthMat (firstSlot r)) (l : X.rank ≤ 1) : X = 0 := by
  apply cols_zero
  intro a ha
  by_contra na
  obtain ⟨w,rfl⟩ := low_collinear l ha na
  obtain ⟨v,hv⟩ := normalized_dot (show w ≠ 0 from fun hw =>
    na (by rw [hw,vecMulVec_zero] at ha; symm; simpa using ha))
  obtain ⟨M,hm⟩ := r.eligible_slice e na v
  have k := (orthMat_iff _ _).mp h _ (first_iff.mpr ⟨r.adjust_A M,r.adjust_N M⟩)
  rw [pairing_swap,pairing_outer,dotProduct_mulVec,
    show vecMul a (r.adjust M) = v from hm,dotProduct_comm,hv] at k
  exact one_ne_zero k

def post (C : Mat4) : Mat4 →ₗ[ℂ] Mat4 where
  toFun M := M * C
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

theorem adjoint (X C M : Mat4) : pairing (X * C.transpose) M = pairing X (M * C) := by
  induction M using Matrix.induction_on with
  | h_add U V p q =>
    rw [Matrix.add_mul,map_add,map_add,p,q]
  | h_std_basis i j z =>
    have eq : Matrix.single i j z = z • vecMulVec (Pi.single i 1) (Pi.single j 1) := by
      rw [unit_outer,Matrix.smul_single,smul_eq_mul,mul_one]
    rw [eq,Matrix.smul_mul,map_smul,map_smul,vecMulVec_mul,
      pairing_outer,pairing_outer,← mulVec_mulVec,mulVec_transpose]

theorem kill_rank {X C : Mat4} (h : X * C.transpose = 0) (high : 3 ≤ C.rank) :
    X.rank ≤ 1 := by
  have l : rowSpace C ≤ LinearMap.ker X.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    change X *ᵥ C.transpose *ᵥ v = 0
    rw [mulVec_mulVec,h,zero_mulVec]
  have d := Submodule.finrank_mono l
  rw [dimRows] at d
  have x := ker_dim X
  omega

end Rank41.Twv

#print axioms Rank41.Twv.first_clean
#print axioms Rank41.Twv.adjoint
#print axioms Rank41.Twv.kill_rank
