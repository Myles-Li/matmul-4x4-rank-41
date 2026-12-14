import GeneralPoint

/-!
# Weighted read maps and deletion of coordinates
Retain the original ambient space of labels. Projection of the output
kernel with any three or fewer coordinates forbidden has the expected
dimension. In particular no hypothesis on the span of active outputs
is needed.
-/

noncomputable section
namespace Rank41
open Module Matrix RectangularCompletion

abbrev Word (K : Type*) (ι : Type*) := ι → K
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
variable (F : Square K ι)

def send (X : M4 K) : M4 K →ₗ[K] Word K ι :=
  LinearMap.pi fun i => F.left i X • F.right i

omit [Fintype ι] in
@[simp] theorem send_apply (X B : M4 K) (i : ι) : send F X B i = F.left i X * F.right i B :=
  rfl

def out : Word K ι →ₗ[K] M4 K where
  toFun w := ∑ i, w i • F.output i
  map_add' u v := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.smul_sum,smul_smul]

theorem recover (h : Correct F) (X B : M4 K) : out F (send F X B) = X * B := h X B

def testOut (s : Finset ι) : Word K ι →ₗ[K] M4 K × (↥s → K) :=
  (out F).prod (LinearMap.pi fun i : ↥s => LinearMap.proj (i : ι))

theorem testOut_apply (s : Finset ι) (w : Word K ι) :
    testOut F s w = (out F w, fun i : ↥s => w i) := rfl

theorem restricted_output (h : Correct F) (s : Finset ι) (hs : s.card < 4) (M : M4 K) :
    ∃ w, out F w = M ∧ ∀ i ∈ s, w i = 0 := by
  induction M using Matrix.induction_on with
  | h_add P Q hp hq =>
    obtain ⟨u,hu,pu⟩ := hp
    obtain ⟨v,hv,pv⟩ := hq
    exact ⟨u+v,by rw [map_add,hu,hv],fun i hi => by simp [pu i hi,pv i hi]⟩
  | h_std_basis i j t =>
    let x : V4 K := Pi.single i 1
    let y : V4 K := Pi.single j 1
    let L : V4 K →ₗ[K] (↥s → K) := LinearMap.pi fun k => evalRow (F.left k) x
    have hn : LinearMap.ker L ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simpa [V4])
    obtain ⟨b,hb,bne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    obtain ⟨d,hd⟩ := normalized_dot bne
    refine ⟨t • send F (vecMulVec x b) (vecMulVec d y),?_,?_⟩
    · rw [map_smul,recover F h,vecMulVec_mul,vecMul_vecMulVec,hd,one_smul]
      unfold x y
      rw [unit_outer,Matrix.smul_single,smul_eq_mul,mul_one]
    · intro k hk
      have eq : F.left k (vecMulVec x b) = 0 := congrFun (LinearMap.mem_ker.mp hb) ⟨k,hk⟩
      simp [eq]

theorem test_surjective (s : Finset ι)
    (fill : ∀ M, ∃ w, out F w = M ∧ ∀ i ∈ s, w i = 0) :
    Function.Surjective (testOut F s) := by
  classical
  rintro ⟨M,v⟩
  let z : Word K ι := fun i => if hi : i ∈ s then v ⟨i,hi⟩ else 0
  obtain ⟨w,hw,q⟩ := fill (M - out F z)
  refine ⟨w + z,?_⟩
  rw [testOut_apply,map_add,hw,sub_add_cancel]
  refine Prod.ext rfl ?_
  funext i
  change w i + z i = v i
  simp [z,q i i.property,i.property]

abbrev outKer (s : Finset ι) := LinearMap.ker (testOut F s)

theorem outKer_mem (s : Finset ι) (w : Word K ι) :
    w ∈ outKer F s ↔ out F w = 0 ∧ ∀ i ∈ s, w i = 0 := by
  rw [LinearMap.mem_ker,testOut_apply]
  change (_ , _) = (0,(0 : ↥s → K)) ↔ _
  rw [Prod.mk.injEq,funext_iff]
  simp [Subtype.forall]

theorem outKer_dim_of_fill (s : Finset ι)
    (fill : ∀ M, ∃ w, out F w = M ∧ ∀ i ∈ s, w i = 0) :
    16 + s.card + finrank K (outKer F s) = Fintype.card ι := by
  have q := (testOut F s).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (test_surjective F s fill),finrank_top] at q
  simpa [outKer,Word,finrank_prod,M4,Mat,finrank_matrix] using q

theorem outKer_dim (h : Correct F) (s : Finset ι) (hs : s.card < 4) :
    16 + s.card + finrank K (outKer F s) = Fintype.card ι :=
  outKer_dim_of_fill F s (restricted_output F h s hs)

omit [Fintype ι] in
theorem send_add (X T B : M4 K) :
    send F (X + T) B = send F X B + send F T B := by
  funext i
  simp [add_mul]

omit [Fintype ι] in
theorem send_smul (c : K) (X B : M4 K) :
    send F (c • X) B = c • send F X B := by
  funext i
  simp [mul_assoc]

omit [Fintype ι] in
theorem send_sub (X T B : M4 K) :
    send F (X - T) B = send F X B - send F T B := by
  funext i
  simp [sub_mul]

theorem weighted_injective (h : Correct F) {x y : V4 K} (hx : x ≠ 0)
    (det : Detects F y) : Function.Injective (send F (vecMulVec x y)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro B eq
  by_contra hn
  obtain ⟨C,hC,pat⟩ := det B hn
  have z : send F (vecMulVec x y) C = 0 := by
    funext i
    have e := congrFun eq i
    simp only [send_apply,Pi.zero_apply,mul_eq_zero] at e ⊢
    exact e.imp_right (pat i)
  have f := recover F h (vecMulVec x y) C
  rw [z,map_zero,vecMulVec_mul] at f
  exact vecMulVec_ne_zero hx hC f.symm

abbrev RowsOff (y : V4 K) := LinearMap.ker (atRow y)

theorem rowsOff_dim {y : V4 K} (hy : y ≠ 0) : finrank K (RowsOff y) = 12 := by
  obtain ⟨d,hd⟩ := normalized_dot hy
  have surj : Function.Surjective (atRow y) :=
    fun v => ⟨vecMulVec d v,by rw [atRow_apply,vecMul_vecMulVec,hd,one_smul]⟩
  have dim := (atRow y).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top] at dim
  have eq : 4 + finrank K (RowsOff y) = 16 := by
    simpa [RowsOff,M4,V4,Mat,finrank_matrix] using dim
  omega

end Rank41

#print axioms Rank41.outKer_dim
#print axioms Rank41.weighted_injective
