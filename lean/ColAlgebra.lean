import ActiveWords

/-! # Coordinate subalgebras of small codimension -/

noncomputable section
namespace Rank41.Column
open Module Matrix Rank41.Incidence



variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem separates {X : Type} [AddCommGroup X] [Module ℂ X] {τ : Type} [Finite τ]
    (u : τ → X) (h : ∀ i, u i ≠ 0) : ∃ f : X →ₗ[ℂ] ℂ, ∀ i, f (u i) ≠ 0 := by
  let P i := LinearMap.ker (Dual.eval ℂ X (u i))
  have p (i) : P i ≠ ⊤ := by
    obtain ⟨f,g,_⟩ := Submodule.exists_le_ker_of_notMem (K := ℂ)
      (show u i ∉ (⊥ : Submodule ℂ X) from h i)
    intro e
    exact g (show f ∈ P i by rw [e]; trivial)
  obtain ⟨f,nf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P p
  exact ⟨f,fun i => nf i⟩

theorem count_axes (S : Submodule ℂ (ι → ℂ))
    (closed : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) :
    ∃ s : Finset ι, 2 * finrank ℂ S ≤ Fintype.card ι + s.card ∧
      ∀ i ∈ s, (Pi.single i 1 : ι → ℂ) ∈ S := by
  classical
  let E (i : ι) : ι → ℂ := Pi.single i 1
  let s := Finset.univ.filter (fun i => E i ∈ S)
  have h (i : ι) : i ∈ s ↔ E i ∈ S := by simp [s]
  obtain ⟨f,nf⟩ := separates (fun i : ↥(sᶜ : Finset ι) => S.mkQ (E i.val)) (by
    intro i e
    exact Finset.mem_compl.mp i.property ((h i).mpr ((Submodule.Quotient.mk_eq_zero S).mp e)))
  let m (x : S) := (f.comp S.mkQ).comp (LinearMap.mulLeft ℂ x.val)
  have k (x : S) : S ≤ LinearMap.ker (m x) := by
    intro y hy
    change f (S.mkQ (x.val * y)) = 0
    rw [show S.mkQ (x.val * y) = 0 from (Submodule.Quotient.mk_eq_zero S).mpr (closed _ x.property _ hy),map_zero]
  let L : S →ₗ[ℂ] ((ι → ℂ) ⧸ S) →ₗ[ℂ] ℂ := {
    toFun x := S.liftQ (m x) (k x)
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro z
      obtain ⟨z,rfl⟩ := S.mkQ_surjective z
      change f (S.mkQ ((x.val + y.val) * z)) = f (S.mkQ (x.val * z)) + f (S.mkQ (y.val * z))
      rw [add_mul,map_add,map_add]
    map_smul' := by
      intro c x
      apply LinearMap.ext
      intro z
      obtain ⟨z,rfl⟩ := S.mkQ_surjective z
      change f (S.mkQ ((c • x.val) * z)) = c • f (S.mkQ (x.val * z))
      rw [smul_mul_assoc,map_smul,map_smul] }
  have sub : (LinearMap.ker L).map S.subtype ≤ supportedOff sᶜ := by
    rintro _ ⟨x,hx,rfl⟩
    apply (off_iff _ _).mpr
    intro i hi
    have g : f (S.mkQ (x.val * E i)) = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (S.mkQ (E i))
    have eq : x.val * E i = x.val i • E i := by
      funext j
      by_cases a : j = i
      · subst j; simp [E]
      simp [E,a]
    rw [eq,map_smul,map_smul,smul_eq_mul] at g
    exact (mul_eq_zero.mp g).resolve_right (nf ⟨i,hi⟩)
  have b := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at b
  have d := dim_off sᶜ
  have c := s.card_compl_add_card
  have v := L.finrank_range_add_finrank_ker
  have w := Submodule.finrank_le (LinearMap.range L)
  rw [finrank_linearMap,finrank_self,mul_one] at w
  have q := S.finrank_quotient_add_finrank
  rw [finrank_pi] at q
  exact ⟨s,(show ∀ d r k u m j n y : ℕ, k ≤ u → m+u=n → m+j=n → r+k=d → r≤y → y+d=n →
      2*d≤n+j by intros;omega) _ _ _ _ _ _ _ _ b d c v w q,fun i => (h i).mp⟩

end Rank41.Column

#print axioms Rank41.Column.count_axes
