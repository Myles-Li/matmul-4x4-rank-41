import SelectPair

/-! # Deleting a plane on which all remaining projected ranks are small -/

noncomputable section
namespace Rank41.Wide
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] (F : Square ℂ ι)

theorem separates_except (h : Correct F) (j : ι) (B : Mat4) (z : ∀ i, i ≠ j → F.right i B = 0) :
    B = 0 := by
  apply Matrix.vecMul_injective
  funext y
  change vecMul y B = vecMul y 0
  rw [vecMul_zero]
  obtain ⟨u,hu,_,_,nu⟩ := common_zero_three (evalCol (F.left j) y) 0 0
  have a : send F (vecMulVec u y) B = 0 := by
    funext k
    by_cases e : k = j
    · subst k
      rw [send_apply,show F.left j (vecMulVec u y) = 0 from hu,zero_mul]
      rfl
    · simp [z _ e]
  have t := recover F h (vecMulVec u y) B
  rw [a,map_zero,vecMulVec_mul,eq_comm,vecMulVec_eq_zero] at t
  exact t.resolve_left nu

theorem thin_projection {A : Mat4} (D : Submodule ℂ V)
    (dim : finrank ℂ D = 2) (L : Mat ℂ 2 4) (z : ∀ w ∈ D, L *ᵥ w = 0)
    (h : A.rank ≤ 1 ∨ (D ≤ rowSpace A ∧ A.rank ≤ 3)) :
    (A * L.transpose).rank ≤ 1 := by
  rcases h with a | ⟨s,d⟩
  · exact (Matrix.rank_mul_le_left _ _).trans a
  let f := L.mulVecLin.domRestrict (rowSpace A)
  have eq : LinearMap.range f = LinearMap.range (L * A.transpose).mulVecLin := by
    ext x
    constructor
    · rintro ⟨⟨w,⟨y,rfl⟩⟩,rfl⟩
      exact ⟨y,(mulVec_mulVec y L A.transpose).symm⟩
    · rintro ⟨y,rfl⟩
      exact ⟨⟨A.transpose *ᵥ y,cols_mem _ _⟩,mulVec_mulVec y L A.transpose⟩
  have m : D ≤ (LinearMap.ker f).map (rowSpace A).subtype :=
    fun v hv => ⟨⟨v,s hv⟩,z v hv,rfl⟩
  have a := Submodule.finrank_mono m
  rw [Submodule.finrank_map_subtype_eq,dim] at a
  have b := f.finrank_range_add_finrank_ker
  rw [eq,dimRows] at b
  change (L * A.transpose).rank + _ = _ at b
  rw [← Matrix.rank_transpose (A * L.transpose),Matrix.transpose_mul,Matrix.transpose_transpose]
  exact (show ∀ p q : ℕ, 2 ≤ q → p + q ≤ 3 → p ≤ 1 by intros; omega) _ _ a (b.le.trans d)

theorem thin_deleted (h : Correct F) (size : Fintype.card ι ≤ 40)
    (j : ι) (d : (first F j).rank = 2)
    (thin : ∀ k, (first F k).rank ≤ 1 ∨
      (rowSpace (first F j) ≤ rowSpace (first F k) ∧ (first F k).rank ≤ 3)) : False := by
  classical
  let D := rowSpace (first F j)
  have two : finrank ℂ D = 2 := (dimRows _).trans d
  obtain ⟨L,J,id,off⟩ := matrix_kernel_section D (k := 2) (by rw [two])
  let P := InputPair.ofRetraction (m := 4) (p := 4) L J id
  let s := Finset.univ.erase j
  let R := retain F s
  have sep (x : columnsIn D) (e : ∀ i, R.right i x.val = 0) : x = 0 :=
    Subtype.ext (separates_except F h j x.val (fun i hi =>
      e ⟨i,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩⟩))
  obtain ⟨p,C,cancel⟩ := ReadSubstitution.cancel_reads
    (fun i => (R.right i).comp P.right) (fun i => (R.right i).domRestrict (columnsIn D)) sep
  let t := Finset.univ.map p
  let U := (tᶜ : Finset ↥s)
  let G : Formula ℂ 4 2 4 ↥U := ⟨fun i => (R.left i).comp P.left,
    fun i => (R.right i).comp (P.right + (columnsIn D).subtype.comp C),fun i => R.output i⟩
  have cor (A B) : G.eval A B = A * B := by
    let Y := P.right B + (C B).val
    let f := fun i => (R.left i (P.left A) * R.right i Y) • R.output i
    have sub : ∀ i, f i ≠ 0 → i ∈ U := by
      intro i ni
      apply Finset.mem_compl.mpr
      rintro hi
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi
      have m : R.right (p k) (P.right B) + R.right (p k) (C B).val = 0 := cancel B k
      exact ni (by unfold f Y; rw [map_add,m,mul_zero,zero_smul])
    have e : G.eval A B = R.eval (P.left A) Y :=
      (Finset.sum_subtype U (fun _ => Iff.rfl) f).symm.trans (Fintype.sum_subset sub)
    rw [e,show R = retain F s from rfl,retain_eval F h]
    · change (A * L) * (J * B + (C B).val) = _
      rw [Matrix.mul_add,Matrix.mul_assoc,← Matrix.mul_assoc L,id,Matrix.one_mul,
        Matrix.mul_assoc,annihilate_columns D L off _ (C B).property,Matrix.mul_zero,add_zero]
    · intro i hi
      have a : i = j := by simpa [s] using hi
      subst i
      exact Or.inl (vanish_read F (i := j) (D := D) le_rfl L off A)
  have low (i : ↥U) : (first G i).rank ≤ 1 := by
    have eq : first G i = first F i.val.val * L.transpose := by
      ext a b
      change F.left i.val.val ((Matrix.single a b (1 : ℂ)) * L) = _
      rw [restricted_read]
      simp [Matrix.single_apply,ite_and]
    rw [eq]
    exact thin_projection D two L off (thin _)
  have a := (all_rank_sums G cor).1
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => low i
  have c : U.card + t.card = Fintype.card ↥s := t.card_compl_add_card
  have e : t.card = 8 := by simp [t,columns_dim,two]
  have f : s.card = Fintype.card ι - 1 := by simp [s]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul,mul_one] at b
  rw [Fintype.card_coe] at c
  omega

end Rank41.Wide

#print axioms Rank41.Wide.thin_deleted
