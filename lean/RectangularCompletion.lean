import Mathlib

/-!
# Completion of restricted rectangular multiplication formulas

For a subspace of the second input, choose matrix units whose cosets form
a quotient basis. Each missing coordinate can be restored with one bilinear
product per output row. Transposition gives the analogous first-input
statement. Two complementary restrictions of one partitioned formula
then give a bound on its length.
-/

namespace RectangularCompletion

open Module

abbrev Mat (K : Type*) (rows cols : ℕ) := Matrix (Fin rows) (Fin cols) K

variable {K : Type*} [Field K]

/-- Each index records two linear input reads and one fixed output matrix. -/
structure Formula (K : Type*) [Field K] (m n p : ℕ) (ι : Type*) where
  left : ι → Mat K m n →ₗ[K] K
  right : ι → Mat K n p →ₗ[K] K
  output : ι → Mat K m p

variable {m n p : ℕ} {ι ι' : Type*} [Fintype ι] [Fintype ι']

def Formula.eval (F : Formula K m n p ι) (A : Mat K m n) (B : Mat K n p) : Mat K m p :=
  ∑ i, (F.left i A * F.right i B) • F.output i

def Formula.reindex (F : Formula K m n p ι) (e : ι' ≃ ι) : Formula K m n p ι' where
  left i := F.left (e i)
  right i := F.right (e i)
  output i := F.output (e i)

theorem Formula.eval_reindex (F : Formula K m n p ι) (e : ι' ≃ ι)
    (A : Mat K m n) (B : Mat K n p) : (F.reindex e).eval A B = F.eval A B :=
  e.sum_comp (fun i => (F.left i A * F.right i B) • F.output i)

/-- A quotient basis lifted to individual matrix units and the associated
coordinate reads. This also covers codimension zero. -/
theorem quotient_units (W : Submodule K (Mat K n p)) :
    ∃ (position : Fin (finrank K (Mat K n p ⧸ W)) → Fin n × Fin p)
      (weight : Fin (finrank K (Mat K n p ⧸ W)) → Mat K n p →ₗ[K] K),
      ∀ B, B - ∑ j, weight j B • Matrix.single (position j).1 (position j).2 (1 : K) ∈ W := by
  classical
  let units := Matrix.stdBasis K (Fin n) (Fin p)
  let v := W.mkQ ∘ units
  obtain ⟨κ, a, ha, hspan, hlin⟩ := exists_linearIndependent' K v
  let _ := Fintype.ofInjective a ha
  have htop : Submodule.span K (Set.range v) = ⊤ := by
    rw [show Set.range v = W.mkQ '' Set.range units from Set.range_comp ..,
      Submodule.span_image, units.span_eq, Submodule.map_top, W.range_mkQ]
  let b := Basis.mk hlin (hspan.trans htop).ge
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  let basis := b.reindex e
  let position := a ∘ e.symm
  have hb (j) : basis j = W.mkQ (Matrix.single (position j).1 (position j).2 (1 : K)) := by
    simp [basis, b, position, v, units]
    obtain ⟨s, t⟩ := a (e.symm j)
    rw [Matrix.stdBasis_eq_single]
  refine ⟨position, fun j => (basis.coord j).comp W.mkQ, fun B => ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero W, ← W.mkQ_apply, map_sub, sub_eq_zero,
    map_sum]
  simpa only [LinearMap.comp_apply, Basis.coord_apply, map_smul, ← hb] using
    (basis.sum_repr (W.mkQ B)).symm

private theorem scaled_unit_product (A : Mat K m n) (a : K) (row : Fin n) (col : Fin p) :
    A * (a • Matrix.single row col (1 : K)) =
      ∑ i : Fin m, (A i row * a) • Matrix.single i col (1 : K) := by
  classical
  rw [Matrix.mul_smul]
  ext i j
  by_cases h : j = col
  · subst j
    simp [Matrix.sum_apply, Matrix.single_apply, mul_comm]
  · simp [Matrix.sum_apply, h, Ne.symm h]

/-- A formula using t products on an arbitrary second-input subspace extends
to all inputs using t + m * codim(W) products. -/
theorem complete_right {t : ℕ} (W : Submodule K (Mat K n p))
    (F : Formula K m n p (Fin t))
    (hF : ∀ A B, B ∈ W → F.eval A B = A * B) :
    ∃ G : Formula K m n p (Fin (t + m * finrank K (Mat K n p ⧸ W))),
      ∀ A B, G.eval A B = A * B := by
  classical
  let d := finrank K (Mat K n p ⧸ W)
  obtain ⟨pos, weight, hW⟩ := quotient_units W
  let lift : Mat K n p →ₗ[K] Mat K n p :=
    ∑ j, (weight j).smulRight (Matrix.single (pos j).1 (pos j).2 (1 : K))
  let proj : Mat K n p →ₗ[K] Mat K n p := LinearMap.id - lift
  have split (B : Mat K n p) : proj B + lift B = B := by simp [proj]
  have hproj (B : Mat K n p) : proj B ∈ W := by
    simpa [proj, lift, LinearMap.sum_apply] using hW B
  let H : Formula K m n p (Fin t ⊕ (Fin d × Fin m)) :=
    { left := Sum.elim F.left (fun ji => Matrix.entryLinearMap K K ji.2 (pos ji.1).1)
      right := Sum.elim (fun i => (F.right i).comp proj) (fun ji => weight ji.1)
      output := Sum.elim F.output (fun ji => Matrix.single ji.2 (pos ji.1).2 (1 : K)) }
  let e : (Fin t ⊕ (Fin d × Fin m)) ≃ Fin (t + m*d) :=
    Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])
  refine ⟨H.reindex e.symm, fun A B => ?_⟩
  rw [Formula.eval_reindex]
  change (∑ i, (H.left i A * H.right i B) • H.output i) = A * B
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  change F.eval A (proj B) + (∑ j : Fin d, ∑ i : Fin m,
    (A i (pos j).1 * weight j B) • Matrix.single i (pos j).2 (1 : K)) = A * B
  rw [hF _ _ (hproj B)]
  simp_rw [← scaled_unit_product]
  rw [← Matrix.mul_sum, ← show A * lift B = A * ∑ j, weight j B •
    Matrix.single (pos j).1 (pos j).2 (1 : K) by simp [lift, LinearMap.sum_apply]]
  rw [← Matrix.mul_add, split]

/-- Transposing a rectangular formula reverses the two inputs. -/
def Formula.transpose (F : Formula K m n p ι) : Formula K p n m ι where
  left i := (F.right i).comp (Matrix.transposeLinearEquiv _ _ K K).toLinearMap
  right i := (F.left i).comp (Matrix.transposeLinearEquiv _ _ K K).toLinearMap
  output i := (F.output i).transpose

theorem Formula.eval_transpose (F : Formula K m n p ι) (A : Mat K p n) (B : Mat K n m) :
    F.transpose.eval A B = (F.eval B.transpose A.transpose).transpose := by
  simp [Formula.eval, Formula.transpose, Matrix.transpose_sum, mul_comm]

/-- A restriction on the first input costs at most one extra product per
output column per missing dimension. -/
theorem complete_left {t : ℕ} (W : Submodule K (Mat K m n))
    (F : Formula K m n p (Fin t))
    (hF : ∀ A B, A ∈ W → F.eval A B = A * B) :
    ∃ G : Formula K m n p (Fin (t + p * finrank K (Mat K m n ⧸ W))),
      ∀ A B, G.eval A B = A * B := by
  let T := Matrix.transposeLinearEquiv (Fin m) (Fin n) K K
  let W' := W.map T.toLinearMap
  have hcodim : finrank K (Mat K n m ⧸ W') = finrank K (Mat K m n ⧸ W) :=
    (Submodule.Quotient.equiv W W' T rfl).symm.finrank_eq
  have hF' (A : Mat K p n) (B : Mat K n m) (hB : B ∈ W') :
      F.transpose.eval A B = A * B := by
    obtain ⟨C, hC, rfl⟩ := hB
    rw [Formula.eval_transpose]
    change (F.eval C A.transpose).transpose = A * C.transpose
    rw [hF _ _ hC, Matrix.transpose_mul, Matrix.transpose_transpose]
  obtain ⟨G, hG⟩ := complete_right W' F.transpose hF'
  let e := finCongr (congrArg (fun x => t + p * x) hcodim)
  refine ⟨G.transpose.reindex e.symm, fun A B => ?_⟩
  rw [Formula.eval_reindex, Formula.eval_transpose, hG, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_transpose]

/-- Apply a full rectangular rank lower bound to two restricted formulas.
The two lengths can be taken from disjoint sets of original indices. -/
theorem two_rectangles_bound {rho s t : ℕ}
    (hrank : ∀ k (G : Formula K m n p (Fin k)), (∀ A B, G.eval A B = A * B) → rho ≤ k)
    (U : Submodule K (Mat K m n)) (W : Submodule K (Mat K n p))
    (F : Formula K m n p (Fin s)) (G : Formula K m n p (Fin t))
    (hF : ∀ A B, A ∈ U → F.eval A B = A * B)
    (hG : ∀ A B, B ∈ W → G.eval A B = A * B) :
    2 * rho ≤ s + t + p * finrank K (Mat K m n ⧸ U) + m * finrank K (Mat K n p ⧸ W) := by
  obtain ⟨F', hF'⟩ := complete_left U F hF
  obtain ⟨G', hG'⟩ := complete_right W G hG
  have h₁ := hrank _ F' hF'
  have h₂ := hrank _ G' hG'
  omega

/-- Maps from rectangular inputs into a larger multiplication which preserve
the output product, for example inclusion into matching middle blocks. -/
structure InputPair (K : Type*) [Field K] (m n N p : ℕ) where
  left : Mat K m n →ₗ[K] Mat K m N
  right : Mat K n p →ₗ[K] Mat K N p
  product : ∀ A B, left A * right B = A * B

variable {N s t : ℕ}

/-- Inclusion and projection for a chosen middle subspace give a rectangular
restriction in any coordinates. -/
def InputPair.ofRetraction (P : Mat K n N) (J : Mat K N n) (h : P * J = 1) :
    InputPair K m n N p where
  left := mulRightLinearMap _ K P
  right := mulLeftLinearMap _ K J
  product A B := by
    change A * P * (J * B) = A * B
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, h, Matrix.one_mul]

private def Formula.slice (F : Formula K m N p ι) (P : InputPair K m n N p)
    (indices : ι' → ι) : Formula K m n p ι' where
  left j := (F.left (indices j)).comp P.left
  right j := (F.right (indices j)).comp P.right
  output j := F.output (indices j)

private theorem Formula.split_slice (F : Formula K m N p (Fin s ⊕ Fin t))
    (P : InputPair K m n N p) (A : Mat K m n) (B : Mat K n p) :
    F.eval (P.left A) (P.right B) =
      (F.slice P Sum.inl).eval A B + (F.slice P Sum.inr).eval A B := by
  simp [Formula.eval, Formula.slice, Fintype.sum_sum_type]

/-- If opposite groups of a single formula disappear on two restricted
rectangles, their disjoint lengths pay both restricted rank bounds. -/
theorem disjoint_rectangles_bound {rho : ℕ}
    (hrank : ∀ k (G : Formula K m n p (Fin k)), (∀ A B, G.eval A B = A * B) → rho ≤ k)
    (P Q : InputPair K m n N p) (U : Submodule K (Mat K m n)) (W : Submodule K (Mat K n p))
    (F : Formula K m N p (Fin s ⊕ Fin t)) (hF : ∀ A B, F.eval A B = A * B)
    (hU : ∀ A ∈ U, ∀ j : Fin t, F.left (.inr j) (P.left A) = 0)
    (hW : ∀ B ∈ W, ∀ i : Fin s, F.right (.inl i) (Q.right B) = 0) :
    2 * rho ≤ s + t + p * finrank K (Mat K m n ⧸ U) + m * finrank K (Mat K n p ⧸ W) := by
  apply two_rectangles_bound hrank U W (F.slice P Sum.inl) (F.slice Q Sum.inr)
  · intro A B ha
    have h := (hF (P.left A) (P.right B)).trans (P.product A B)
    rw [F.split_slice] at h
    have vanished : (F.slice P Sum.inr).eval A B = 0 := by
      simp [Formula.eval, Formula.slice, hU A ha]
    simpa only [vanished, add_zero] using h
  · intro A B hb
    have h := (hF (Q.left A) (Q.right B)).trans (Q.product A B)
    rw [F.split_slice] at h
    have vanished : (F.slice Q Sum.inl).eval A B = 0 := by
      simp [Formula.eval, Formula.slice, hW B hb]
    simpa only [vanished, zero_add] using h

/-- The geometric application requires the vanishing groups and a total
codimension at most three. The rectangular lower bound of 26 is explicit. -/
theorem forty_of_complementary_restrictions
    (h26 : ∀ k (G : Formula K 4 2 4 (Fin k)), (∀ A B, G.eval A B = A * B) → 26 ≤ k)
    (P Q : InputPair K 4 2 4 4) (U : Submodule K (Mat K 4 2)) (W : Submodule K (Mat K 2 4))
    (F : Formula K 4 4 4 (Fin s ⊕ Fin t)) (hF : ∀ A B, F.eval A B = A * B)
    (hU : ∀ A ∈ U, ∀ j : Fin t, F.left (.inr j) (P.left A) = 0)
    (hW : ∀ B ∈ W, ∀ i : Fin s, F.right (.inl i) (Q.right B) = 0)
    (hd : finrank K (Mat K 4 2 ⧸ U) + finrank K (Mat K 2 4 ⧸ W) ≤ 3) :
    40 ≤ s + t := by
  have h := disjoint_rectangles_bound h26 P Q U W F hF hU hW
  omega

end RectangularCompletion

#print axioms RectangularCompletion.quotient_units
#print axioms RectangularCompletion.complete_right
#print axioms RectangularCompletion.complete_left
#print axioms RectangularCompletion.two_rectangles_bound
#print axioms RectangularCompletion.disjoint_rectangles_bound
#print axioms RectangularCompletion.forty_of_complementary_restrictions
