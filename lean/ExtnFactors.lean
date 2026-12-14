import ExtnSection

/-! # Polynomial sections with additional tests -/

noncomputable section
namespace Rank41.Extn
open Module Filter

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

theorem detected_section [FiniteDimensional ℂ X] {A : ℂ → X →ₗ[ℂ] Y}
    (h : ∀ x, Curve (fun t => A t x)) (D : X →ₗ[ℂ] Z)
    (bad : ∀ᶠ t in cofinite, ∃ x, A t x = 0 ∧ D x ≠ 0) :
    ∃ f : ℂ → X, Curve f ∧ (∀ᶠ t in cofinite, D (f t) ≠ 0) ∧ ∀ t, A t (f t) = 0 := by
  suffices ∀ d : ℕ, finrank ℂ X ≤ d →
      ∃ f : ℂ → X, Curve f ∧ (∀ᶠ t in cofinite, D (f t) ≠ 0) ∧ ∀ t, A t (f t) = 0 from
    this _ le_rfl
  intro d
  induction d generalizing X with
  | zero =>
    intro hd
    have : Subsingleton X := finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
    obtain ⟨t,x,_,nx⟩ := bad.exists
    exact False.elim (nx (by rw [Subsingleton.elim x 0,map_zero]))
  | succ d ih =>
    intro hd
    have n : ∀ᶠ t in cofinite, ¬Function.Injective (A t) := by
      filter_upwards [bad] with t ht
      obtain ⟨x,hx,q⟩ := ht
      intro inj
      exact q (by rw [inj (hx.trans (map_zero _).symm),map_zero])
    obtain ⟨f,_,_,p,_,nf,ef⟩ := primitive h n
    by_cases e : ∀ t, D (f t) = 0
    · obtain ⟨l,hl⟩ := separate (nf 0)
      have dW : finrank ℂ (LinearMap.ker l) ≤ d := by
        have s : LinearMap.ker l ≠ ⊤ := by
          intro eq
          exact hl (show f 0 ∈ LinearMap.ker l by rw [eq]; trivial)
        have k := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr s)
        rw [finrank_top] at k
        omega
      let W := LinearMap.ker l
      have b : ∀ᶠ t in cofinite, ∃ w : W, A t w.val = 0 ∧ D w.val ≠ 0 := by
        filter_upwards [bad,(p.curve.map l).generic_ne (a := 0) hl] with t ht nt
        obtain ⟨x,hx,q⟩ := ht
        let c := l x / l (f t)
        have m : x - c • f t ∈ W := by
          change l (x - c • f t) = 0
          rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nt,sub_self]
        refine ⟨⟨_,m⟩,?_,?_⟩
        · change A t (x - c • f t) = 0
          rw [map_sub,map_smul,hx,ef,smul_zero,sub_zero]
        · change D (x - c • f t) ≠ 0
          rwa [map_sub,map_smul,e,smul_zero,sub_zero]
      obtain ⟨g,u,v,w⟩ := ih (A := fun t => (A t).domRestrict W)
        (fun x => h x.val) (D.domRestrict W) b dW
      exact ⟨_,u.map W.subtype,v,w⟩
    push Not at e
    obtain ⟨t,ht⟩ := e
    exact ⟨_,p.curve,(p.curve.map D).generic_ne (a := t) ht,ef⟩

/-- Removing common factors preserves homogeneous constraints at general parameters. -/
theorem primitive_condition {P : ℂ → X → Prop}
    (hom : ∀ t c x, c ≠ (0 : ℂ) → P t (c • x) → P t x)
    {f : ℂ → X} (h : Curve f) (p : ∀ᶠ t in cofinite, f t ≠ 0)
    (k : ∀ᶠ t in cofinite, P t (f t)) :
    ∃ (u : ℂ → X) (d : ℕ) (v : X), Runs u d v ∧ v ≠ 0 ∧
      (∀ t, u t ≠ 0) ∧ ∀ᶠ t in cofinite, P t (u t) := by
  obtain ⟨d,v,hf⟩ := h
  induction d generalizing f v with
  | zero =>
    have a : v ≠ 0 := by
      obtain ⟨t,e⟩ := p.exists
      rwa [← hf.at_zero t]
    exact ⟨_,_,_,hf,a,fun t => hf.at_zero t ▸ a,k⟩
  | succ d ih =>
    by_cases z : v = 0
    · subst v
      obtain ⟨w,g⟩ := hf.lower
      exact ih p k w g
    by_cases e : ∀ t, f t ≠ 0
    · exact ⟨_,_,_,hf,z,e,k⟩
    push Not at e
    obtain ⟨a,ha⟩ := e
    obtain ⟨g,q,s⟩ := hf.diff a
    have eq (t) : f t = (t-a) • g t := by simpa only [ha,sub_zero] using s t
    refine ih ?_ ?_ v q
    · filter_upwards [p] with t np
      intro r
      exact np (by rw [eq,r,smul_zero])
    · filter_upwards [eventually_cofinite_ne a,k] with t ht kt
      exact hom _ _ _ (sub_ne_zero.mpr ht) (by rwa [← eq])

theorem factor_ker (A : X →ₗ[ℂ] Y) (B : X →ₗ[ℂ] Z)
    (h : ∀ x, A x = 0 → B x = 0) :
    ∃ C : Y →ₗ[ℂ] Z, ∀ x, B x = C (A x) := by
  obtain ⟨p,hp⟩ := (LinearMap.range A).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  obtain ⟨s,hs⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  refine ⟨B.comp (s.comp p),?_⟩
  intro x
  have q : p (A x) = A.rangeRestrict x := LinearMap.congr_fun hp (A.rangeRestrict x)
  have r : A (s (A.rangeRestrict x)) = A x := congrArg Subtype.val
    (LinearMap.congr_fun hs (A.rangeRestrict x))
  change B x = B (s (p (A x)))
  rw [q,← sub_eq_zero,← map_sub]
  exact h _ (by rw [map_sub,r,sub_self])

theorem Curve.pair {f : ℂ → X} {g : ℂ → Y} (h : Curve f) (k : Curve g) :
    Curve (fun t => (f t,g t)) := by
  simpa using (h.map (LinearMap.inl ℂ X Y)).add (k.map (LinearMap.inr ℂ X Y))

variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

theorem moving_factor [FiniteDimensional ℂ M] [FiniteDimensional ℂ Z]
    [FiniteDimensional ℂ Y] (A : ℂ → X →ₗ[ℂ] Y)
    (ha : Curve A) (B : ℂ → M →ₗ[ℂ] N) (hb : Curve B) (L : M →ₗ[ℂ] X →ₗ[ℂ] Z)
    (bad : ∀ᶠ t in cofinite, ∃ m, m ≠ 0 ∧ B t m = 0 ∧ ∀ x, A t x = 0 → L m x = 0) :
    ∃ (u : ℂ → M) (d : ℕ) (v : M), Runs u d v ∧ v ≠ 0 ∧ (∀ t, u t ≠ 0) ∧
      ∀ᶠ t in cofinite, B t (u t) = 0 ∧ ∀ x, A t x = 0 → L (u t) x = 0 := by
  let F := Y →ₗ[ℂ] Z
  let p := LinearMap.fst ℂ M F
  let q := LinearMap.snd ℂ M F
  let H (t : ℂ) : M × F →ₗ[ℂ] N × (X →ₗ[ℂ] Z) :=
    ((B t).comp p).prod (L.comp p - (LinearMap.lcomp ℂ Z (A t)).comp q)
  have hc (x) : Curve (fun t => H t x) :=
    (hb.map (LinearMap.applyₗ (p x))).pair ((Curve.const (L (p x))).sub
      (ha.map (LinearMap.compRight ℂ (q x))))
  have b : ∀ᶠ t in cofinite, ∃ x, H t x = 0 ∧ p x ≠ 0 := by
    filter_upwards [bad] with t ht
    obtain ⟨m,nm,bm,z⟩ := ht
    obtain ⟨C,hC⟩ := factor_ker (A t) (L m) z
    refine ⟨(m,C),Prod.ext bm ?_,nm⟩
    change L m - C.comp (A t) = 0
    exact sub_eq_zero.mpr (LinearMap.ext hC)
  obtain ⟨f,h,n,k⟩ := detected_section hc p b
  refine primitive_condition (P := fun t m => B t m = 0 ∧ ∀ x, A t x = 0 → L m x = 0) ?_ (h.map p) n ?_
  · intro t c x nc g
    exact ⟨by simpa only [map_smul,smul_eq_zero,or_iff_right nc] using g.1,fun u v => by
      have w := g.2 u v
      rw [map_smul,LinearMap.smul_apply] at w
      exact (smul_eq_zero.mp w).resolve_left nc⟩
  · apply Eventually.of_forall
    intro t
    have a : L (p (f t)) - (q (f t)).comp (A t) = 0 := congrArg Prod.snd (k t)
    refine ⟨congrArg Prod.fst (k t),fun x hx => ?_⟩
    rw [sub_eq_zero.mp a,LinearMap.comp_apply,hx,map_zero]

end Rank41.Extn

#print axioms Rank41.Extn.moving_factor
