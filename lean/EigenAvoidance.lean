import TangentQuotient

/-! # The eigenvector obstruction for a pure tangent
We only need a word of minimal support. The proof works over any field
once the finite support avoidance property is supplied. -/

noncomputable section
namespace Rank41
open Module Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
variable {F : Square K ι} {x y p : V4 K}

/-- Scalar proportionality on one nonzero physical word would transfer to
a word detected by y, since only the vanishing coordinates matter. -/
theorem no_scalar (h : Correct F) (det : Detects F y) (ind : ∀ c : K, p ≠ c • x)
    (B : M4 K) (hb : B ≠ 0) (c : K) :
    send F (vecMulVec p y) B ≠ c • send F (vecMulVec x y) B := by
  intro eq
  let T := vecMulVec (p - c • x) y
  have z : send F T B = 0 := by
    have et : T = vecMulVec p y - c • vecMulVec x y := by
      change colOuter y (p - c • x) = _
      rw [map_sub,map_smul,colOuter_apply,colOuter_apply]
    rw [et,send_sub,send_smul,eq,sub_self]
  obtain ⟨C,good,pat⟩ := det B hb
  have z' : send F T C = 0 := by
    funext i
    have e := congrFun z i
    simp only [send_apply,Pi.zero_apply,mul_eq_zero] at e ⊢
    exact e.imp_right (pat i)
  have r := recover F h T C
  rw [z',map_zero,vecMulVec_mul] at r
  exact vecMulVec_ne_zero (sub_ne_zero.mpr (ind c)) good r.symm

/-- A diagonal operation cannot act on a nonzero physical subspace in
this way. There is no need to assume the field algebraically closed. -/
theorem no_invariant (h : Correct F) (hx : x ≠ 0) (det : Detects F y)
    (ind : ∀ c : K, p ≠ c • x) (keep : Respects F (vecMulVec x y) (vecMulVec p y))
    (S : Submodule K (M4 K)) (hne : S ≠ ⊥)
    (inv : ∀ B ∈ S, ∃ C ∈ S, send F (vecMulVec x y) C = send F (vecMulVec p y) B) :
    False := by
  let X := vecMulVec x y
  let W := send F X
  let support := fun B => {i | W B i ≠ 0}
  let family : Set (Set ι) := {s | ∃ B ∈ S, B ≠ 0 ∧ support B = s}
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have ne : family.Nonempty := ⟨_,u,hu,nu,rfl⟩
  obtain ⟨s,⟨B,hB,nB,rfl⟩,m⟩ :=
    Set.Finite.exists_minimalFor id family (Set.toFinite _) ne
  have nz : W B ≠ 0 := by
    rw [← map_zero W]
    exact (weighted_injective F h hx det).ne nB
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  change W B i ≠ 0 at hi
  obtain ⟨C,hC,eq⟩ := inv B hB
  let c := W C i / W B i
  let D := C - c • B
  have ds : D ∈ S := S.sub_mem hC (S.smul_mem c hB)
  have dn : D ≠ 0 := by
    intro he
    have hc : C = c • B := sub_eq_zero.mp he
    apply no_scalar h det ind B nB c
    rw [← eq,hc,map_smul]
  have sub : support D ⊆ support B := by
    intro k hk
    change W D k ≠ 0 at hk
    change W B k ≠ 0
    intro z
    apply hk
    have v : W C k = 0 := by
      change send F X C k = 0
      have e : F.left k X * F.right k B = 0 := z
      rw [eq,send_apply]
      exact mul_eq_zero.mpr ((mul_eq_zero.mp e).imp_left (keep k))
    rw [show D = C - c • B from rfl,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,z,
      smul_zero,sub_zero,v]
  have back : support B ⊆ support D := m ⟨D,ds,dn,rfl⟩ sub
  have f : W D i ≠ 0 := back (a := i) hi
  apply f
  rw [show D = C - c • B from rfl,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,show c = W C i / W B i from rfl,div_mul_cancel₀ _ hi,sub_self]

theorem pure_nonzero (h : Correct F) (hx : x ≠ 0) (hy : y ≠ 0) (det : Detects F y)
    (ind : ∀ c : K, p ≠ c • x) (keep : Respects F (vecMulVec x y) (vecMulVec p y)) :
    ∃ B : M4 K, vecMul y B = 0 ∧ defect F (vecMulVec x y) (vecMulVec p y) B ≠ 0 := by
  by_contra! allz
  have ne : RowsOff y ≠ ⊥ := by
    intro e
    have t := rowsOff_dim hy
    rw [e,finrank_bot] at t
    contradiction
  apply no_invariant h hx det ind keep (RowsOff y) ne
  intro B hB
  have hz : vecMul y B = 0 := hB
  obtain ⟨C,eq⟩ := (defect_zero _ _ _ _).mp (allz B hz)
  refine ⟨C,?_,eq⟩
  have w := congrArg (out F) eq
  rw [recover F h,recover F h,vecMulVec_mul,vecMulVec_mul,hz,vecMulVec_zero] at w
  change vecMul y C = 0
  by_contra bad
  exact vecMulVec_ne_zero hx bad w

end Rank41

#print axioms Rank41.pure_nonzero
