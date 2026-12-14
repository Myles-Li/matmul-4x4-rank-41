import CubVertex

/-! # Excluding a crossing of two supported rows on an inner plane -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D : Submodule ℂ V}
    {T : Submodule ℂ Mat4}

theorem cost_two (c : CorrectOn F T) (d : finrank ℂ D = 2)
    (l : T ≤ columnsIn D) (k : 2 ≤ finrank ℂ T) :
    finrank ℂ T + 3 ≤ Fintype.card ι := by
  have v := Submodule.finrank_mono l
  rw [columns_dim,d] at v
  by_cases a : 3 ≤ finrank ℂ T
  · have q := (plane_costs c d l).1.1 a
    omega
  have b := block_bound _ _ _ l (pool_contains _ _ c)
  rw [d] at b
  have q := output_floor F
  have r := output_ceiling F
  by_cases j : 2 ≤ finrank ℂ (pool F)
  · omega
  have m : T.map trMat ≤ columnsIn (pool F) := by
    rintro _ ⟨B,hB,rfl⟩ x
    change B.transpose *ᵥ x ∈ pool F
    rw [mulVec_transpose]
    exact pool_contains F _ c hB x
  have w := on_line (flip_input c) (show finrank ℂ (pool F) = 1 by omega) m
  rw [tr_dim] at w
  omega

theorem left_count [DecidableEq ι] (h : Correct F) (n : Fintype.card ι ≤ 40)
    (s : Finset ι) (p : finrank ℂ D = 2) (k : 2 ≤ finrank ℂ (other F D s)) :
    sᶜ.card ≤ 29 + rk (visible F.transpose (ann D) sᶜ) := by
  obtain ⟨a,b,L,R,_,c,_,_,_,v⟩ := two_crops h D s
  have t := isolated_dim F.transpose (ann D) sᶜ
  have e := ann_dim D
  rw [p] at e
  have d : finrank ℂ (ann D) = 2 := Nat.add_left_cancel e
  rw [d] at t
  have u := cost_two c d (iso_le _ _ _) k
  rw [Fintype.card_fin] at u
  have w := s.card_compl_add_card
  omega

theorem thin_read (A : LabelRead) (L : Mat ℂ 2 4) (off : ∀ v ∈ ann D, L *ᵥ v = 0)
    {H : Submodule ℂ V} (d : 3 ≤ finrank ℂ H)
    (k : ∀ x ∈ D, ∀ w ∈ H, A (vecMulVec x w) = 0) :
    ((entries A).transpose * L.transpose).rank ≤ 1 := by
  have l : LinearMap.range ((entries A).transpose * L.transpose).mulVecLin ≤ ann H := by
    rintro _ ⟨x,rfl⟩
    apply ann_iff.mpr
    intro w hw
    change (((entries A).transpose * L.transpose) *ᵥ x) ⬝ᵥ w = 0
    rw [← mulVec_mulVec,← read_outer']
    apply k _ _ _ hw
    rw [← ann_ann D]
    apply ann_iff.mpr
    intro u hu
    rw [dotProduct_comm,dotProduct_mulVec,vecMul_transpose,off u hu,zero_dotProduct]
  have v := ann_dim H
  have lim : finrank ℂ (ann H) ≤ 1 := by omega
  exact (Submodule.finrank_mono l).trans lim

omit [Fintype ι] in
theorem rank_deficit {κ : Type} [Fintype κ] (G : Formula ℂ 4 2 4 κ)
    (cor : ∀ A B, G.eval A B = A * B) (few : Fintype.card κ ≤ 29)
    (I : Finset ι) (two : I.card = 2) (j : κ ↪ ι)
    (low : ∀ i, j i ∉ I → (first G i).rank ≤ 1) : False := by
  have a := (all_rank_sums G cor).1
  have b : ∑ i, (first G i).rank ≤ ∑ i : κ, (1 + if j i ∈ I then (1 : ℕ) else 0) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases h : j i ∈ I
    · rw [if_pos h]
      simpa using (first G i).rank_le_card_width
    rw [if_neg h]
    exact low i h
  let t := Finset.univ.filter (fun i => j i ∈ I)
  have l : t.map j ⊆ I := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hi
    exact (Finset.mem_filter.mp hu).2
  have z := Finset.card_le_card l
  rw [Finset.card_map,two] at z
  exact (show ¬ 4*2*4 ≤ Fintype.card κ + t.card from by omega)
      (by simpa [Finset.sum_add_distrib,Finset.sum_ite,t] using a.trans b)

set_option maxHeartbeats 600000 in
theorem no_low_plane [DecidableEq ι] (h : Correct F) (n : Fintype.card ι ≤ 40)
    (s : Finset ι) (p : finrank ℂ D = 2) (k : 2 ≤ finrank ℂ (other F D s))
    (m : columnsIn D ≤ freeInputs F s) (I : Finset ι) (two : I.card = 2)
    (thin : ∀ i ∉ I, ∃ H : Submodule ℂ V, 3 ≤ finrank ℂ H ∧
      ∀ x ∈ D, ∀ w ∈ H, F.right i (vecMulVec x w) = 0) : False := by
  classical
  obtain ⟨L,J,id,off⟩ := matrix_kernel_section (ann D) (k := 2)
    (by rw [← p]; exact ann_dim D)
  let P := InputPair.ofRetraction (m := 4) (p := 4) L J id
  let W := visible F.transpose (ann D) sᶜ
  obtain ⟨a,ha⟩ := W.rangeRestrict.exists_rightInverse_of_surjective W.range_rangeRestrict
  let u := (columnsIn (ann D)).subtype.comp a
  let R := retain F.transpose sᶜ
  have sep (x) (e : ∀ i, R.right i (u x) = 0) : x = 0 := by
    rw [← show W.rangeRestrict (a x) = x from LinearMap.congr_fun ha x]
    exact Subtype.ext (funext e)
  obtain ⟨q,C,fix⟩ := ReadSubstitution.cancel_reads
    (fun i => (R.right i).comp P.right) (fun i => (R.right i).comp u) sep
  let t := Finset.univ.map q
  let U := (tᶜ : Finset ↥(sᶜ))
  let G : Formula ℂ 4 2 4 ↥U := ⟨fun i => (R.left i).comp P.left,
    fun i => (R.right i).comp (P.right + u.comp C),fun i => R.output i⟩
  have cor (A B) : G.eval A B = A * B := by
    let Y := P.right B + u (C B)
    let f := fun i => (R.left i (P.left A) * R.right i Y) • R.output i
    have sub : ∀ i, f i ≠ 0 → i ∈ U := by
      intro i ni
      apply Finset.mem_compl.mpr
      rintro hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      have v : R.right (q j) (P.right B) + R.right (q j) (u (C B)) = 0 := fix B j
      exact ni (by unfold f Y; rw [map_add,v,mul_zero,zero_smul])
    have e : G.eval A B = R.eval (P.left A) Y :=
      (Finset.sum_subtype U (fun _ => Iff.rfl) f).symm.trans (Fintype.sum_subset sub)
    rw [e,show R = retain F.transpose sᶜ from rfl,retain_eval _ (transpose_correct h)]
    · change (A * L) * (J * B + (a (C B)).val) = _
      rw [Matrix.mul_add,Matrix.mul_assoc,← Matrix.mul_assoc L,id,Matrix.one_mul,
        Matrix.mul_assoc,annihilate_columns _ L off _ (a (C B)).property,Matrix.mul_zero,add_zero]
    intro i hi
    left
    change F.right i (A * L).transpose = 0
    apply m _ i (Finset.notMem_compl.mp hi)
    rw [← ann_ann D]
    apply (Restriction.off_iff _ _).mpr
    intro x hx
    rw [← mulVec_mulVec,off x hx,mulVec_zero]
  let j : ↥U ↪ ι := ⟨fun i => i.val.val,fun _ _ e => Subtype.ext (Subtype.ext e)⟩
  have low (i : ↥U) (ni : j i ∉ I) : (first G i).rank ≤ 1 := by
    have eq : first G i = first F.transpose (j i) * L.transpose := by
      ext a b
      change F.transpose.left (j i) ((Matrix.single a b (1 : ℂ)) * L) = _
      rw [restricted_read]
      simp [Matrix.single_apply,ite_and]
    have e : first F.transpose (j i) = (entries (F.right (j i))).transpose := by
      ext a b
      change F.right (j i) (Matrix.single a b (1 : ℂ)).transpose = _
      rw [transpose_single]
      rfl
    obtain ⟨H,m,kH⟩ := thin _ ni
    rw [eq,e]
    exact thin_read _ _ off m kH
  apply rank_deficit _ cor _ I two j low
  have c : U.card + t.card = Fintype.card ↥(sᶜ) := t.card_compl_add_card
  have b : t.card = rk W := by simp [t,rk]
  have v := left_count h n s p k
  rw [Fintype.card_coe,b] at c
  rw [Fintype.card_coe]
  change sᶜ.card ≤ 29 + rk W at v
  omega

variable {r : Radial 40}

theorem no_cross (g : r.Rich) (o : Generic r.F r.y) (d : finrank ℂ r.simult = 16)
    {z : perp r.y} (nz : z ≠ 0) {u w : V} (nu : u ≠ 0) (nw : w ∉ ray u)
    (a : u ∈ r.slots z) (b : w ∈ r.slots z)
    {D : Submodule ℂ V} (p : finrank ℂ D = 2) (l : ground r.F (r.missing z u ∩ r.missing z w) ≤ D) :
    False := by
  obtain ⟨s,m,k⟩ := crossing_block g o d nz nu nw a b p l
  apply no_low_plane r.correct (by simp) s p k m r.I g.two
  intro i hi
  obtain ⟨H,t,h⟩ := three_rows g o d nz nu nw a b p l i hi
  exact ⟨H,t,fun x hx v hv => (h _ hx _ hv).2⟩

end Rank41.Cub

#print axioms Rank41.Cub.no_low_plane
#print axioms Rank41.Cub.no_cross
