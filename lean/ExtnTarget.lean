import ExtnFactors

/-! # A fixed target on a line of faithful products -/

noncomputable section
namespace Rank41.Extn
open Module Filter

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

theorem independent_line {f : ℂ → X} {d : ℕ} {v z : X}
    (h : Runs f d v) (nv : v ≠ 0) (nf : ∀ t, f t ≠ 0)
    (k : ∀ᶠ t in cofinite, f t ∈ Submodule.span ℂ {z}) : d = 0 := by
  let D := Submodule.span ℂ {z}
  have e : ∀ᶠ t in cofinite, D.mkQ (f t) = 0 := by
    filter_upwards [k] with t ht using (Submodule.Quotient.mk_eq_zero _).mpr ht
  obtain ⟨l,hl⟩ := separate nv
  by_contra nd
  obtain ⟨t,ht⟩ := h.root nd l hl
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.Quotient.mk_eq_zero D).mp ((h.map D.mkQ).vanishing_all e t))
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.Quotient.mk_eq_zero D).mp ((h.map D.mkQ).vanishing e))
  have nc : c ≠ 0 := by rintro rfl; exact nf t (hc.symm.trans (zero_smul _ _))
  rw [← hc,map_smul] at ht
  exact hl (by rw [← hr,map_smul,(smul_eq_zero.mp ht).resolve_left nc,smul_zero])

theorem to_single [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z]
    (A : X →ₗ[ℂ] Y) (L : X →ₗ[ℂ] Z) (K : Submodule ℂ Z)
    (d : finrank ℂ K ≤ finrank ℂ (LinearMap.ker A))
    (s : ∀ x, A x = 0 → L x ∈ K) {z : Z} (hz : z ∈ K) (nz : z ≠ 0) :
    ∃ x, x ≠ 0 ∧ A x = 0 ∧ L x ∈ Submodule.span ℂ {z} := by
  let W := LinearMap.ker A
  let k : K := ⟨z,hz⟩
  let D := Submodule.span ℂ {k}
  let p := (L.domRestrict W).codRestrict K (fun x => s _ x.property)
  have h := D.finrank_quotient_add_finrank
  rw [show finrank ℂ D = 1 from finrank_span_singleton (show k ≠ 0 from
    fun e => nz (congrArg Subtype.val e))] at h
  have ne : LinearMap.ker (D.mkQ.comp p) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by unfold W; omega)
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero D).mp
    (show D.mkQ (p w) = 0 from hw))
  exact ⟨w.val,fun e => nw (Subtype.ext e),w.property,
    Submodule.mem_span_singleton.mpr ⟨a,congrArg Subtype.val ha⟩⟩

variable {M N U : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup U] [Module ℂ U]

theorem no_fixed_target [FiniteDimensional ℂ M] [FiniteDimensional ℂ Z]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    (A : U →ₗ[ℂ] X →ₗ[ℂ] Y) (B : U →ₗ[ℂ] M →ₗ[ℂ] N) (L : M →ₗ[ℂ] X →ₗ[ℂ] Z)
    (K : Submodule ℂ Z) (nk : K ≠ ⊥) (a b : U)
    (dis : ∀ x, A a x = 0 → A b x = 0 → x = 0)
    (faith : ∀ w, (w = b ∨ ∃ t : ℂ, w = a + t • b) →
      ∀ m, m ≠ 0 → B w m = 0 → ∀ x, x ≠ 0 → A w x = 0 → L m x ≠ 0)
    (bad : ∀ᶠ t : ℂ in cofinite, finrank ℂ K ≤ finrank ℂ (LinearMap.ker (A (a+t • b))) ∧
      ∃ m, m ≠ 0 ∧ B (a+t • b) m = 0 ∧ ∀ x, A (a+t • b) x = 0 → L m x ∈ K) : False := by
  let C := LinearMap.compRight (M := X) ℂ K.mkQ
  let P := fun t : ℂ => a + t • b
  have p : Runs P 1 b := .succ _ (.const _)
  obtain ⟨f,d,v,hf,nv,nf,ef⟩ := moving_factor _ (p.curve.map A) _ (p.curve.map B)
    (C.comp L) (by
      filter_upwards [bad] with t ht
      obtain ⟨m,nm,bm,s⟩ := ht.2
      exact ⟨m,nm,bm,fun x hx => (Submodule.Quotient.mk_eq_zero K).mpr (s _ hx)⟩)
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nk
  let D := Submodule.span ℂ {z}
  let J (t : ℂ) := (A (P t)).prod (D.mkQ.comp (L (f t)))
  have hp (x : X) : Curve (fun t => J t x) :=
    ((p.curve.map A).map (LinearMap.applyₗ x)).pair
      (((hf.curve.map L).map (LinearMap.applyₗ x)).map D.mkQ)
  have hj : ∀ᶠ t in cofinite, ¬ Function.Injective (J t) := by
    filter_upwards [ef,bad] with t ht kt
    obtain ⟨x,nx,ax,c⟩ := to_single (A (P t)) (L (f t)) K kt.1
      (fun x hx => (Submodule.Quotient.mk_eq_zero K).mp (ht.2 x hx)) hz nz
    intro i
    exact nx (i (show J t x = J t 0 by
      rw [map_zero]
      exact Prod.ext ax ((Submodule.Quotient.mk_eq_zero D).mpr c)))
  obtain ⟨g,e,w,hg,nw,ng,eg⟩ := primitive hp hj
  have m := p.bilinear B hf
  have y : ∀ᶠ t in cofinite, B (P t) (f t) = 0 := ef.mono fun _ h => h.1
  have x (t) : A (P t) (g t) = 0 := congrArg Prod.fst (eg t)
  have d0 : e ≠ 0 := by
    rintro rfl
    apply nw
    apply dis
    · simpa only [P,zero_smul,add_zero,hg.at_zero] using x 0
    exact (p.bilinear A hg).vanishing (Eventually.of_forall x)
  have d1 := independent_line (hf.bilinear L hg)
    (faith _ (Or.inl rfl) _ nv (m.vanishing y) _ nw
      ((p.bilinear A hg).vanishing (Eventually.of_forall x)))
    (fun t => faith _ (Or.inr ⟨t,rfl⟩) _ (nf t) (m.vanishing_all y t) _ (ng t) (x t))
    (z := z) (Eventually.of_forall fun t =>
      (Submodule.Quotient.mk_eq_zero D).mp (congrArg Prod.snd (eg t)))
  omega

end Rank41.Extn

#print axioms Rank41.Extn.no_fixed_target
