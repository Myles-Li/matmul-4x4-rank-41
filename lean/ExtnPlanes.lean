import ExtnAvoid

/-! # Only two possible matching planes through the polar point -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence Radial Motion Pencil Filter
variable {n : ℕ} (r : Radial n)

variable {P L P' L' : Pair} {l : Form}

theorem factor_ann (D : Submodule ℂ T) (x y : T)
    (h : ∀ f : Form, D ≤ LinearMap.ker f → f x * f y = 0) : x ∈ D ∨ y ∈ D := by
  by_contra! n
  obtain ⟨f,hf,kf⟩ := Submodule.exists_le_ker_of_notMem n.1
  obtain ⟨g,hg,kg⟩ := Submodule.exists_le_ker_of_notMem n.2
  have sx := (mul_eq_zero.mp (h f kf)).resolve_left hf
  have sy := (mul_eq_zero.mp (h g kg)).resolve_right hg
  have e := h (f+g) (fun z hz => by rw [LinearMap.mem_ker,LinearMap.add_apply,
    show f z = 0 from kf hz,show g z = 0 from kg hz,add_zero])
  rw [LinearMap.add_apply,LinearMap.add_apply,sx,sy,zero_add,add_zero] at e
  exact mul_ne_zero hf hg e

theorem determinant_mem (P L : Pair) (hl : ∀ x, l (P x) = 0) :
    determinant P L l ∈ LinearMap.range P := by
  unfold determinant
  rw [minor_apply,hl,hl,zero_smul,zero_smul,zero_add,zero_add]
  exact ⟨l (L e₂) • e₁ - l (L e₁) • e₂,by rw [map_sub,map_smul,map_smul]⟩

theorem determinant_factor (P L : Pair) (D : Submodule ℂ T)
    (m : determinant P L l ∈ D) (hl : ∀ x, l (P x) = 0)
    (z : ∀ f : Form, D ≤ LinearMap.ker f → f (determinant P L f) = 0) :
    LinearMap.range P ≤ D ∨ L (l (L e₂) • e₁ - l (L e₁) • e₂) ∈ D := by
  by_cases h : LinearMap.range P ≤ D
  · exact .inl h
  let y := L (l (L e₂) • e₁ - l (L e₁) • e₂)
  have u (i : Two) (hi : i = e₁ ∨ i = e₂) : P i ∈ D ∨ y ∈ D := by
    apply factor_ann
    intro f hf
    have k : f (determinant P L l) = 0 := hf m
    have q := z f hf
    unfold determinant at k q
    rw [minor_apply,hl,hl,zero_smul,zero_smul,zero_add,zero_add,map_sub,map_smul,map_smul,
      smul_eq_mul,smul_eq_mul] at k
    rw [minor_eval] at q
    have d := (mul_eq_zero.mp q).resolve_left two_ne_zero
    unfold y
    rw [map_sub,map_smul,map_smul,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    rcases hi with rfl|rfl
    · linear_combination f (L e₁) * k - l (L e₁) * d
    · linear_combination f (L e₂) * k - l (L e₂) * d
  refine .inr (Classical.byContradiction fun ny => h ?_)
  rintro _ ⟨x,rfl⟩
  rw [two_eval]
  exact D.add_mem (D.smul_mem _ ((u _ (.inl rfl)).resolve_right ny))
    (D.smul_mem _ ((u _ (.inr rfl)).resolve_right ny))

def opposite (P L : Pair) (l : Form) : Submodule ℂ T :=
  line (determinant P L l) ⊔ line (L (l (L e₂) • e₁ - l (L e₁) • e₂))

theorem two_planes (f : LinearPencil.Free P L) (g : LinearPencil.Free P' L')
    (hl : ∀ x, l (P x) = 0) (hk : ∀ x, l (P' x) = 0)
    (n : determinant P L l ≠ 0) (m : determinant P L ∈ line (determinant P' L')) :
    LinearMap.range P' = LinearMap.range P ∨ LinearMap.range P' = opposite P L l := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp m
  let x := l (L e₂) • e₁ - l (L e₁) • e₂
  have h : P x = determinant P L l := by
    unfold x determinant
    rw [map_sub,map_smul,map_smul,minor_apply,hl,hl,zero_smul,zero_smul,zero_add,zero_add]
  have member : determinant P L l ∈ LinearMap.range P' := by
    rw [← hc,LinearMap.smul_apply]
    exact (LinearMap.range P').smul_mem _ (determinant_mem _ _ hk)
  have z (q : Form) (hq : LinearMap.range P' ≤ LinearMap.ker q) :
      q (determinant P L q) = 0 := by
    have y (u) : q (P' u) = 0 := hq ⟨_,rfl⟩
    rw [← hc,LinearMap.smul_apply,map_smul]
    unfold determinant
    rw [minor_eval,y,y,zero_mul,zero_mul,sub_zero,mul_zero,smul_zero]
  have d := (LinearMap.finrank_range_of_inj g.left).trans dim_two
  rcases determinant_factor _ _ _ member hl z with sub|t
  · exact .inl (Submodule.eq_of_le_of_finrank_le sub
      (d.trans (dim_two.symm.trans (LinearMap.finrank_range_of_inj f.left).symm)).le).symm
  right
  have sub : opposite P L l ≤ LinearMap.range P' := sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr member)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr t)
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le sub
  have lt : line (determinant P L l) < opposite P L l := by
    apply lt_of_le_of_ne le_sup_left
    intro e
    have m : L x ∈ line (determinant P L l) :=
      (sup_eq_left.mp e.symm) (Submodule.mem_span_singleton_self _)
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp m
    have zx := f.apart s x (by rw [h,hs])
    exact n (h.symm.trans (by rw [zx,map_zero]))
  have up := Submodule.finrank_lt_finrank_of_lt lt
  rw [show finrank ℂ (line (determinant P L l)) = 1 from finrank_span_singleton n] at up
  exact d.le.trans up

end Rank41.Extn

#print axioms Rank41.Extn.two_planes
