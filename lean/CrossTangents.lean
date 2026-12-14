import TangentQuotient

/-! # Comparing two tangents by commuting their diagonal weights
If both residue classes vanish, the two physical corrections can be
interchanged. This proves the needed kernel inclusion directly, with
no assumption of a perfect pairing between two quotient spaces. -/

noncomputable section
namespace Rank41
open Module Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
variable {F : Square K ι} {x y a b c d : V4 K}

/-- Independence of a and c modulo x. -/
def Apart (x a c : V4 K) : Prop :=
  ∀ u v w : K, u • a + v • c = w • x → u = 0 ∧ v = 0

omit [Fintype ι] in
theorem cross_words {X S T B C D : M4 K} (s : Respects F X S) (t : Respects F X T)
    (p : send F X C = send F S B) (q : send F X D = send F T B) :
    send F S D = send F T C := by
  funext k
  have u := congrFun p k
  have v := congrFun q k
  simp only [send_apply] at u v ⊢
  by_cases h : F.left k X = 0
  · rw [s k h,t k h,zero_mul,zero_mul]
  · apply mul_left_cancel₀ h
    linear_combination F.left k S * v - F.left k T * u

theorem outer_cancel (hx : x ≠ 0) {u v : V4 K}
    (eq : vecMulVec x u = vecMulVec x v) : u = v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  funext k
  exact mul_left_cancel₀ (show x i ≠ 0 from hi) (congrArg (fun M : M4 K => M i k) eq)

theorem recover_row (h : Correct F) (hx : x ≠ 0) {B C : M4 K}
    (b0 : vecMul y B = 0) (eq : send F (vecMulVec x y) C = send F (tangent x y a b) B) :
    vecMul y C = vecMul b B := by
  have r := congrArg (out F) eq
  rw [recover F h,recover F h,tangent,Matrix.add_mul,vecMulVec_mul,vecMulVec_mul,
    vecMulVec_mul,b0,vecMulVec_zero,zero_add] at r
  exact outer_cancel hx r

theorem outer_apart (ind : Apart x a c) {u v r t : V4 K}
    (eq : vecMulVec a v + vecMulVec x r = vecMulVec c u + vecMulVec x t) :
    u = 0 ∧ v = 0 := by
  have step (k : Fin 4) : u k = 0 ∧ v k = 0 := by
    have e : v k • a + (-u k) • c = (t k - r k) • x := by
      funext j
      have h := congrArg (fun M : M4 K => M j k) eq
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.add_apply,vecMulVec_apply] at h ⊢
      linear_combination h
    have q := ind _ _ _ e
    exact ⟨neg_eq_zero.mp q.2,q.1⟩
  exact ⟨funext fun k => (step k).1, funext fun k => (step k).2⟩

/-- If two tangents have independent first components modulo x, their
joint kernel is contained in the kernel of the two b-row evaluations. -/
theorem joint_inclusion (h : Correct F) (hx : x ≠ 0) (ind : Apart x a c)
    (s : Respects F (vecMulVec x y) (tangent x y a b))
    (t : Respects F (vecMulVec x y) (tangent x y c d))
    (B : M4 K) (hz : vecMul y B = 0)
    (u : defect F (vecMulVec x y) (tangent x y a b) B = 0)
    (v : defect F (vecMulVec x y) (tangent x y c d) B = 0) :
    vecMul b B = 0 ∧ vecMul d B = 0 := by
  obtain ⟨C,p⟩ := (defect_zero _ _ _ _).mp u
  obtain ⟨D,q⟩ := (defect_zero _ _ _ _).mp v
  have cross := congrArg (out F) (cross_words s t p q)
  rw [recover F h,recover F h] at cross
  simp only [tangent,Matrix.add_mul,vecMulVec_mul,recover_row h hx hz p,
    recover_row h hx hz q] at cross
  exact outer_apart ind cross

def rowPair (y b d : V4 K) : (RowsOff y) →ₗ[K] (V4 K × V4 K) :=
  ((atRow b).prod (atRow d)).comp (RowsOff y).subtype

/-- The geometric surjectivity hypothesis, without any genericity convention. -/
def FreeRows (y b d : V4 K) : Prop :=
  ∀ u v : V4 K, ∃ B : M4 K, vecMul y B = 0 ∧ vecMul b B = u ∧ vecMul d B = v

theorem rowPair_rank (r : FreeRows y b d) :
    finrank K (LinearMap.range (rowPair y b d)) = 8 := by
  have surj : Function.Surjective (rowPair y b d) := by
    rintro ⟨u,v⟩
    obtain ⟨B,hB,hu,hv⟩ := r u v
    exact ⟨⟨B,hB⟩,Prod.ext hu hv⟩
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_prod]
  simp [V4]

theorem joint_saturation {I : Finset ι} (h : Correct F) (hx : x ≠ 0) (hy : y ≠ 0)
    (sil : Silent F (vecMulVec x y) I)
    (small : finrank K (gap F (vecMulVec x y) I) ≤ 4)
    (ind : Apart x a c) (rows : FreeRows y b d)
    (s : Respects F (vecMulVec x y) (tangent x y a b))
    (t : Respects F (vecMulVec x y) (tangent x y c d))
    (B : M4 K) (hz : vecMul y B = 0) (hb : vecMul b B = 0) (hd : vecMul d B = 0) :
    defect F (vecMulVec x y) (tangent x y a b) B = 0 ∧
    defect F (vecMulVec x y) (tangent x y c d) B = 0 := by
  let L := (tangentMap h hy sil s).prod (tangentMap h hy sil t)
  let R := rowPair y b d
  have inc : LinearMap.ker L ≤ LinearMap.ker R := by
    intro U hu
    have e := LinearMap.mem_ker.mp hu
    have pair := joint_inclusion h hx ind s t U U.property
      (congrArg (fun z => z.1.val) e) (congrArg (fun z => z.2.val) e)
    exact LinearMap.mem_ker.mpr (Prod.ext pair.1 pair.2)
  have eq : LinearMap.ker L = LinearMap.ker R := by
    apply Submodule.eq_of_le_of_finrank_le inc
    have l := L.finrank_range_add_finrank_ker
    have r := R.finrank_range_add_finrank_ker
    have n : finrank K (LinearMap.range R) = 8 := rowPair_rank rows
    have ub := Submodule.finrank_le (LinearMap.range L)
    rw [finrank_prod] at ub
    omega
  let U : RowsOff y := ⟨B,hz⟩
  have mem : U ∈ LinearMap.ker R := LinearMap.mem_ker.mpr (Prod.ext hb hd)
  rw [← eq] at mem
  have e := LinearMap.mem_ker.mp mem
  exact ⟨congrArg (fun z => z.1.val) e,congrArg (fun z => z.2.val) e⟩

end Rank41

#print axioms Rank41.joint_saturation
