import ExactLength
import ReadSubstitution
import RectangularRank26

/-! Section 5. Right substitutions on arbitrary rectangular restrictions.
The unused directions are allowed to depend on the first restriction.
A formula can be restricted after deleting a specified family of labels. -/

namespace Rank41
open Module RectangularCompletion
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {m n p N : ℕ}

/-- Exclude a finite set on which every summand is identically zero. -/
theorem shrink (G : Formula K m n p ι) (s : Finset ι)
    (z : ∀ i ∈ s, ∀ A B, (G.left i A * G.right i B) • G.output i = 0) :
    ∃ (k : ℕ) (H : Formula K m n p (Fin k)),
      k + s.card = Fintype.card ι ∧ ∀ A B, H.eval A B = G.eval A B := by
  classical
  let T : Formula K m n p (↥(sᶜ : Finset ι)) :=
    ⟨fun i => G.left i, fun i => G.right i, fun i => G.output i⟩
  refine ⟨_, T.reindex (Fintype.equivFin _).symm, ?_, ?_⟩
  · rw [Fintype.card_coe]
    exact s.card_compl_add_card
  · intro A B
    rw [Formula.eval_reindex]
    let f (i : ι) := (G.left i A * G.right i B) • G.output i
    have q : ∀ i, f i ≠ 0 → i ∈ (sᶜ : Finset ι) :=
      fun i hi => Finset.mem_compl.mpr fun h => hi (z i h A B)
    exact (Finset.sum_subtype (sᶜ : Finset ι) (fun _ => Iff.rfl) f).symm.trans
      (Fintype.sum_subset q)

/-- The right reads of a full square formula separate inputs. -/
theorem right_separates (F : Square K ι) (h : Correct F) (B : Mat K 4 4)
    (zero : ∀ i, F.right i B = 0) : B = 0 := by
  simpa [Formula.eval,zero] using (h 1 B).symm

theorem left_separates (F : Square K ι) (h : Correct F) (A : Mat K 4 4)
    (zero : ∀ i, F.left i A = 0) : A = 0 := by
  simpa [Formula.eval,zero] using (h A 1).symm

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A family of free right corrections eliminates dim V actual labels.
The resulting formula retains the first reads in their original coordinates. -/
theorem substitute_right (F : Formula K m N p ι)
    (P : Mat K m n →ₗ[K] Mat K m N)
    (J : Mat K n p →ₗ[K] Mat K N p) (L : V →ₗ[K] Mat K N p)
    (sep : ∀ v, (∀ i, F.right i (L v) = 0) → v = 0) :
    ∃ (k : ℕ) (G : Formula K m n p (Fin k)) (C : Mat K n p →ₗ[K] V),
      k + finrank K V = Fintype.card ι ∧
      ∀ A B, G.eval A B = F.eval (P A) (J B + L (C B)) := by
  classical
  obtain ⟨pos,C,cancel⟩ := ReadSubstitution.cancel_reads
    (fun i => (F.right i).comp J) (fun i => (F.right i).comp L) sep
  let H : Formula K m n p ι := ⟨fun i => (F.left i).comp P,
    fun i => (F.right i).comp (J + L.comp C), F.output⟩
  let s := Finset.univ.map pos
  have z : ∀ i ∈ s, ∀ A B, (H.left i A * H.right i B) • H.output i = 0 := by
    intro i hi A B
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    have hc : F.right (pos j) (J B) + F.right (pos j) (L (C B)) = 0 := cancel B j
    simp [H,hc]
  obtain ⟨k,G,hk,hG⟩ := shrink H s z
  exact ⟨k,G,C,by simpa [s] using hk,hG⟩

theorem rectangle_bound_with_free_columns (F : Square K ι) (h : Correct F)
    (P : InputPair K 4 2 4 4) (L : V →ₗ[K] Mat K 4 4) (inj : Function.Injective L)
    (zero : ∀ A v, P.left A * L v = 0) :
    26 + finrank K V ≤ Fintype.card ι := by
  have sep (v) (hv : ∀ i, F.right i (L v) = 0) : v = 0 := by
    apply inj
    rw [map_zero]
    exact right_separates F h _ hv
  obtain ⟨k,G,C,hk,hG⟩ := substitute_right F P.left P.right L sep
  have g : ∀ A B, G.eval A B = A * B := by
    intro A B
    rw [hG,h,Matrix.mul_add,P.product,zero,add_zero]
  rw [← hk]
  exact Nat.add_le_add_right (RectangularRank26.length_at_least_26 G g) _

def topHalf (K : Type*) [Field K] : Mat K 2 4 :=
  !![1,0,0,0;0,1,0,0]
def bottomHalf (K : Type*) [Field K] : Mat K 2 4 :=
  !![0,0,1,0;0,0,0,1]

theorem halves (K : Type*) [Field K] :
    topHalf K * (topHalf K).transpose = 1 ∧
    topHalf K * (bottomHalf K).transpose = 0 ∧
    bottomHalf K * (bottomHalf K).transpose = 1 := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [topHalf,bottomHalf,Matrix.mul_apply,Fin.sum_univ_four]

/-- A direct unconditional checkpoint. Restrict the first input to two
columns and cancel eight second reads before invoking the rectangular theorem. -/
theorem lower34 (K : Type*) [Field K] : LowerBound K 34 := by
  intro n F h
  obtain ⟨id₁,zero,id₂⟩ := halves K
  let P : InputPair K 4 2 4 4 :=
    InputPair.ofRetraction (topHalf K) (topHalf K).transpose id₁
  let L : Mat K 2 4 →ₗ[K] Mat K 4 4 :=
    mulLeftLinearMap _ K (bottomHalf K).transpose
  have inj : Function.Injective L := by
    intro X Y hx
    have e := congrArg (fun Z => bottomHalf K * Z) hx
    change bottomHalf K * ((bottomHalf K).transpose * X) =
      bottomHalf K * ((bottomHalf K).transpose * Y) at e
    simpa only [← Matrix.mul_assoc, id₂, Matrix.one_mul] using e
  have z (A : Mat K 4 2) (B : Mat K 2 4) : P.left A * L B = 0 := by
    change A * topHalf K * ((bottomHalf K).transpose * B) = 0
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (topHalf K),zero,Matrix.zero_mul,Matrix.mul_zero]
  simpa [Mat,finrank_matrix] using rectangle_bound_with_free_columns F h P L inj z

theorem rational34 :
    ∀ r, OMA.S_aist_rank_4x4_matrix_multiplication_char0.HasRankDecomposition r → 34 ≤ r :=
  catalogue_of_complex (lower34 ℂ)

end Rank41

#print axioms Rank41.substitute_right
#print axioms Rank41.lower34
#print axioms Rank41.rational34
