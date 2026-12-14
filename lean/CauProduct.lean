import CauChain

/-! # Dimension bounds for products of words in a shifted pencil -/

noncomputable section
namespace Rank41.Cauchy
open Module Filter

section

variable {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {t : A} {U V W Z H S : Submodule ℂ A}

theorem cut_small (a : W ≤ Z) (b : finrank ℂ Z ≤ finrank ℂ W + 1)
    (S : Submodule ℂ A) :
    finrank ℂ ↥(Z ⊓ S) ≤ finrank ℂ ↥(W ⊓ S) + 1 := by
  have m := Submodule.finrank_mono (sup_le a (inf_le_left : Z ⊓ S ≤ Z))
  have e := Submodule.finrank_sup_add_finrank_inf_eq W (Z ⊓ S)
  rw [← inf_assoc,inf_eq_left.mpr a] at e
  omega

/-- The product of two subspaces lying in short chains on the same diagonal
is covered by one chain with the sum of the two degree bounds. -/
theorem product_size {x y : A} {d e : ℕ} (a : H ≤ chain t x d) (b : U ≤ chain t y e) :
    finrank ℂ ↥(H * U) ≤ d + e + 1 := by
  have s : H * U ≤ chain t x d * chain t y e :=
    Submodule.mul_le.mpr fun _ h _ k => Submodule.mul_mem_mul (a h) (b k)
  exact (Submodule.finrank_mono (s.trans chain_mul)).trans (chain_size t (x*y) (d+e))

/-- Each invariant coordinate cut of the target admits its own degree bound. -/
theorem cover (p : Free (LinearMap.mulLeft ℂ t) V)
    (s : ∀ᶠ h : ℂ in cofinite,
      finrank ℂ ↥(U ⊔ V.map (LinearMap.mulLeft ℂ t - h • LinearMap.id)) ≤ finrank ℂ V + 1)
    (m : S.map (LinearMap.mulLeft ℂ t) ≤ S) :
    ∃ x, U ⊓ S ≤ chain t x (finrank ℂ ↥(V ⊓ S)) := by
  obtain ⟨W,l,w,b⟩ := extension p s
  have a : W ≤ U ⊔ W := le_sup_right
  have j : (W ⊓ S).map (LinearMap.mulLeft ℂ t) ≤ (U ⊔ W) ⊓ S :=
    le_inf ((Submodule.map_mono inf_le_left).trans w)
      ((Submodule.map_mono inf_le_right).trans m)
  obtain ⟨x,hx⟩ := chain_cover (p.mono (inf_le_left.trans l)) (inf_le_inf_right S a) j
    (cut_small a b S)
  exact ⟨x,(inf_le_inf_right S le_sup_left).trans (hx.trans
    (chain_mono (Submodule.finrank_mono (inf_le_inf_right S l))))⟩

theorem cover_all (p : Free (LinearMap.mulLeft ℂ t) V)
    (s : ∀ᶠ h : ℂ in cofinite,
      finrank ℂ ↥(U ⊔ V.map (LinearMap.mulLeft ℂ t - h • LinearMap.id)) ≤ finrank ℂ V + 1) :
    ∃ x, U ≤ chain t x (finrank ℂ V) := by
  have z := cover p s (S := ⊤) le_top
  rw [inf_top_eq,inf_top_eq] at z
  exact z

theorem mixed (p : Free (LinearMap.mulLeft ℂ t) V)
    (s : ∀ᶠ h : ℂ in cofinite,
      finrank ℂ ↥(U ⊔ V.map (LinearMap.mulLeft ℂ t - h • LinearMap.id)) ≤ finrank ℂ V + 1)
    (m : S.map (LinearMap.mulLeft ℂ t) ≤ S) (a : H ≤ U) (b : H ≤ S) :
    finrank ℂ ↥(H * U) ≤ finrank ℂ V + finrank ℂ ↥(V ⊓ S) + 1 := by
  obtain ⟨_,h⟩ := cover p s m
  obtain ⟨_,k⟩ := cover_all p s
  rw [Nat.add_comm (finrank ℂ V)]
  exact product_size ((le_inf a b).trans h) k

theorem square (p : Free (LinearMap.mulLeft ℂ t) V)
    (s : ∀ᶠ h : ℂ in cofinite,
      finrank ℂ ↥(U ⊔ V.map (LinearMap.mulLeft ℂ t - h • LinearMap.id)) ≤ finrank ℂ V + 1) :
    finrank ℂ ↥(U * U) ≤ 2 * finrank ℂ V + 1 := by
  obtain ⟨_,h⟩ := cover_all p s
  rw [two_mul]
  exact product_size h h

end

variable {I : Type} {t : I → ℂ} {V : Submodule ℂ (I → ℂ)}

/-- Coordinate words with support contained in a given label set. -/
def support (s : Set I) : Submodule ℂ (I → ℂ) where
  carrier := {v | ∀ i ∉ s, v i = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} h k i hi := by rw [Pi.add_apply,h i hi,k i hi,add_zero]
  smul_mem' c x h i hi := by rw [Pi.smul_apply,h i hi,smul_zero]

theorem stable (t : I → ℂ) (s : Set I) :
    (support s).map (LinearMap.mulLeft ℂ t) ≤ support s := by
  rintro _ ⟨v,h,rfl⟩ i hi
  change t i * v i = 0
  rw [h i hi,mul_zero]

theorem of_groups (g : ∀ h : ℂ, ∀ v ∈ V, (∀ i, t i ≠ h → v i = 0) → v = 0) :
    Free (LinearMap.mulLeft ℂ t) V := by
  intro h v hv e
  apply g h v hv
  intro i hi
  have f : t i * v i = h * v i := congrFun e i
  exact (mul_eq_zero.mp (show (t i - h) * v i = 0 by rw [sub_mul,f,sub_self])).resolve_left
    (sub_ne_zero.mpr hi)

end Rank41.Cauchy

#print axioms Rank41.Cauchy.cover_all
#print axioms Rank41.Cauchy.mixed
#print axioms Rank41.Cauchy.square
#print axioms Rank41.Cauchy.of_groups
