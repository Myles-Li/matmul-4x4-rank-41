import CauShift

/-! # A single Krylov chain and its pointwise products -/

noncomputable section
namespace Rank41.Cauchy
open Module

section

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    {D : End ℂ Y} {W Z : Submodule ℂ Y}

/-- A nonzero invariant subspace over the complex field has an eigenvector. -/
theorem Free.growth (p : Free D W) (b : 0 < finrank ℂ W) :
    finrank ℂ W < finrank ℂ ↥(W ⊔ W.map D) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne le_sup_left ?_
  intro e
  have s (x : W) : D x.val ∈ W :=
    e.ge (Submodule.mem_sup_right ⟨_,x.property,rfl⟩)
  let T := (D.domRestrict W).codRestrict W s
  have : Nontrivial W := finrank_pos_iff.mp b
  obtain ⟨a,u⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v,hv⟩ := u.exists_hasEigenvector
  exact hv.2 (Subtype.ext (p a v.val v.property (congrArg Subtype.val hv.apply_eq_smul)))

/-- Passing to the preimage shortens the chain by one step. -/
theorem Free.step (p : Free D W) (b : 0 < finrank ℂ W)
    (a : W ≤ Z) (m : W.map D ≤ Z) (s : finrank ℂ Z ≤ finrank ℂ W + 1) :
    W ⊔ W.map D = Z ∧ finrank ℂ ↥(W ⊓ W.comap D) + 1 = finrank ℂ W := by
  have le := sup_le a m
  have hi := Submodule.finrank_mono le
  have lo := p.growth b
  have w := p.preimage W
  exact ⟨Submodule.eq_of_le_of_finrank_le le (by omega),by omega⟩

end

variable {A : Type} [CommRing A] [Algebra ℂ A]
    {t x y : A} {d e : ℕ} {W Z : Submodule ℂ A}

/-- Multiples of one word by polynomials of degree at most d. -/
def chain (t x : A) (d : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ (Set.range fun i : Fin (d+1) => t ^ (i : ℕ) * x)

theorem chain_mem (t x : A) {i d : ℕ} (h : i ≤ d) : t ^ i * x ∈ chain t x d :=
  Submodule.subset_span ⟨⟨i,Nat.lt_succ_of_le h⟩,rfl⟩

theorem chain_base (t x : A) (d : ℕ) : x ∈ chain t x d := by
  simpa only [pow_zero,one_mul] using chain_mem t x (Nat.zero_le d)

theorem chain_mono (h : d ≤ e) : chain t x d ≤ chain t x e := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact chain_mem _ _ ((Nat.le_of_lt_succ i.isLt).trans h)

theorem chain_next : (chain t x d).map (LinearMap.mulLeft ℂ t) ≤ chain t x (d+1) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change t * (t ^ (i : ℕ) * x) ∈ chain t x (d+1)
  rw [← mul_assoc,← pow_succ']
  exact chain_mem _ _ i.isLt

theorem chain_size (t x : A) (d : ℕ) : finrank ℂ (chain t x d) ≤ d+1 := by
  classical
  let P := fun i : Fin (d+1) => t ^ (i : ℕ) * x
  have q := finrank_span_le_card (R := ℂ) (Set.range P)
  rw [Set.toFinset_card] at q
  exact q.trans ((Fintype.card_range_le P).trans (Fintype.card_fin _).le)

theorem chain_mul : chain t x d * chain t y e ≤ chain t (x*y) (d+e) := by
  rw [chain,chain,Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  change t ^ i.val * x * (t ^ j.val * y) ∈ chain t (x*y) (d+e)
  rw [mul_mul_mul_comm,← pow_add]
  exact chain_mem _ _ (Nat.add_le_add (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt))

variable [FiniteDimensional ℂ A]

theorem chain_cover (p : Free (LinearMap.mulLeft ℂ t) W) (a : W ≤ Z)
    (m : W.map (LinearMap.mulLeft ℂ t) ≤ Z) (s : finrank ℂ Z ≤ finrank ℂ W + 1) :
    ∃ x, Z ≤ chain t x (finrank ℂ W) := by
  generalize eq : finrank ℂ W = n
  induction n generalizing W Z with
  | zero =>
    obtain ⟨x,hx⟩ := finrank_le_one_iff.mp (show finrank ℂ Z ≤ 1 by omega)
    refine ⟨x.val,fun z hz => ?_⟩
    obtain ⟨c,hc⟩ := hx ⟨z,hz⟩
    rw [← show c • x.val = z from congrArg Subtype.val hc]
    exact Submodule.smul_mem _ _ (chain_base _ _ _)
  | succ n ih =>
    obtain ⟨e,h⟩ := p.step (by omega) a m s
    have u := p.mono (show W ⊓ W.comap (LinearMap.mulLeft ℂ t) ≤ W from inf_le_left)
    obtain ⟨x,hx⟩ := ih u inf_le_left (Submodule.map_le_iff_le_comap.mpr inf_le_right)
      (by omega) (by omega)
    refine ⟨x,?_⟩
    rw [← e]
    exact sup_le (hx.trans (chain_mono (Nat.le_succ _)))
      ((Submodule.map_mono hx).trans chain_next)

end Rank41.Cauchy

#print axioms Rank41.Cauchy.chain_mul
#print axioms Rank41.Cauchy.chain_cover
