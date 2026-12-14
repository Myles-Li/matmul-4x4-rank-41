import WeightedReads

/-! # Dimensions of the tangent obstruction
Use the quotient by all physical words. Restricted to the output kernel
it is the same as quotienting by the physical words with yB = 0.
This allows us to omit the choice of a physical correction in the
definition of the tangent maps. -/

noncomputable section
namespace Rank41
open Module Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
variable (F : Square K ι)

abbrev Residue (X : M4 K) := Word K ι ⧸ LinearMap.range (send F X)

def defect (X T : M4 K) : M4 K →ₗ[K] Residue F X :=
  (LinearMap.range (send F X)).mkQ.comp (send F T)

omit [Fintype ι] in
theorem defect_zero (X T B : M4 K) :
    defect F X T B = 0 ↔ ∃ C, send F X C = send F T B := by
  rw [defect,LinearMap.comp_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

omit [Fintype ι] in
theorem defect_add (X S T B : M4 K) :
    defect F X (S+T) B = defect F X S B + defect F X T B := by
  simp only [defect,LinearMap.comp_apply,send_add,map_add]

omit [Fintype ι] in
theorem defect_smul (c : K) (X T B : M4 K) :
    defect F X (c • T) B = c • defect F X T B := by
  simp only [defect,LinearMap.comp_apply,send_smul,map_smul]

def gapMap (X : M4 K) (s : Finset ι) : (outKer F s) →ₗ[K] Residue F X :=
  (LinearMap.range (send F X)).mkQ.comp (outKer F s).subtype

abbrev gap (X : M4 K) (s : Finset ι) := LinearMap.range (gapMap F X s)

def Silent (X : M4 K) (s : Finset ι) : Prop := ∀ k ∈ s, F.left k X = 0

variable {F} {x y : V4 K} {s : Finset ι}

theorem gap_bound_of_dim (h : Correct F) (hx : x ≠ 0) (hy : y ≠ 0) (det : Detects F y)
    (a : 16 + s.card + finrank K (outKer F s) = Fintype.card ι)
    (sil : Silent F (vecMulVec x y) s) :
    28 + s.card + finrank K (gap F (vecMulVec x y) s) ≤ Fintype.card ι := by
  let X := vecMulVec x y
  let P := (send F X).comp (RowsOff y).subtype
  have hp (B : RowsOff y) : P B ∈ outKer F s := by
    rw [outKer_mem]
    change out F (send F X B) = 0 ∧ _
    have v : vecMul y B.val = 0 := B.property
    rw [recover F h,vecMulVec_mul,v,vecMulVec_zero]
    exact ⟨rfl, fun k hk => by simp [P,X,sil k hk]⟩
  let L := P.codRestrict (outKer F s) hp
  have linj : Function.Injective L := by
    intro u v e
    exact Subtype.ext (weighted_injective F h hx det (congrArg Subtype.val e))
  have le : LinearMap.range L ≤ LinearMap.ker (gapMap F X s) := by
    rintro _ ⟨B,rfl⟩
    rw [LinearMap.mem_ker,gapMap,LinearMap.comp_apply,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨B.val,rfl⟩
  have q := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj linj, rowsOff_dim hy] at q
  have z := (gapMap F X s).finrank_range_add_finrank_ker
  change 28 + s.card + finrank K (LinearMap.range (gapMap F X s)) ≤ _
  omega

theorem gap_bound (h : Correct F) (hx : x ≠ 0) (hy : y ≠ 0) (det : Detects F y)
    (hs : s.card < 4) (sil : Silent F (vecMulVec x y) s) :
    28 + s.card + finrank K (gap F (vecMulVec x y) s) ≤ Fintype.card ι :=
  gap_bound_of_dim h hx hy det (outKer_dim F h s hs) sil

theorem defect_mem (h : Correct F) (hy : y ≠ 0) (sil : Silent F (vecMulVec x y) s)
    {a b : V4 K} (keep : Respects F (vecMulVec x y) (tangent x y a b)) (B : M4 K)
    (hz : vecMul y B = 0) :
    defect F (vecMulVec x y) (tangent x y a b) B ∈ gap F (vecMulVec x y) s := by
  obtain ⟨d,hd⟩ := normalized_dot hy
  let X := vecMulVec x y
  let T := tangent x y a b
  let C := vecMulVec d (vecMul b B)
  let w := send F T B - send F X C
  have hw : w ∈ outKer F s := by
    rw [outKer_mem]
    constructor
    · unfold w
      rw [map_sub,recover F h,recover F h]
      simp [X,T,tangent,C,Matrix.add_mul,vecMulVec_mul,hz,vecMul_vecMulVec,hd]
    · intro k hk
      have u : F.left k X = 0 := sil k hk
      have v : F.left k T = 0 := keep k u
      simp [w,u,v]
  refine ⟨⟨w,hw⟩,?_⟩
  let π := (LinearMap.range (send F X)).mkQ
  have hc : π (send F X C) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨C,rfl⟩
  change π (send F T B - send F X C) = π (send F T B)
  rw [map_sub,hc,sub_zero]

/-- The linear map on the twelve-dimensional second-input space. -/
def tangentMap (h : Correct F) (hy : y ≠ 0) (sil : Silent F (vecMulVec x y) s)
    {a b : V4 K} (keep : Respects F (vecMulVec x y) (tangent x y a b)) :
    (RowsOff y) →ₗ[K] gap F (vecMulVec x y) s :=
  ((defect F (vecMulVec x y) (tangent x y a b)).comp (RowsOff y).subtype).codRestrict _
    (fun B => defect_mem h hy sil keep B B.property)

end Rank41

#print axioms Rank41.gap_bound
#print axioms Rank41.defect_mem
