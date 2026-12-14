import ExtnCurve

/-! # A primitive polynomial section of a varying kernel -/

noncomputable section
namespace Rank41.Extn
open Module Filter

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

namespace Curve

variable {f g : ℂ → X} {v w : X} {n m : ℕ}

theorem const (x : X) : Curve (fun _ => x) := (Runs.const x).curve

theorem line (x y : X) : Curve (fun t => x + t • y) :=
  (Runs.succ x (.const y)).curve

theorem id : Curve (fun t => t) := by simpa using line (0 : ℂ) 1

theorem map (h : Curve f) (L : X →ₗ[ℂ] Y) : Curve (fun t => L (f t)) := by
  obtain ⟨_,_,p⟩ := h
  exact (p.map L).curve

theorem add (hf : Curve f) (hg : Curve g) : Curve (fun t => f t + g t) := by
  obtain ⟨n,_,p⟩ := hf
  obtain ⟨m,_,q⟩ := hg
  exact ((p.pad (show n < n+m+1 by omega)).add (q.pad (by omega))).curve

theorem sub (hf : Curve f) (hg : Curve g) : Curve (fun t => f t - g t) := by
  simpa only [LinearMap.neg_apply,LinearMap.id_apply,sub_eq_add_neg] using
    hf.add (hg.map (-(LinearMap.id : X →ₗ[ℂ] X)))

theorem bilinear (L : X →ₗ[ℂ] Y →ₗ[ℂ] Z) (h : Curve f) {g : ℂ → Y} (k : Curve g) :
    Curve (fun t => L (f t) (g t)) := by
  obtain ⟨_,_,p⟩ := h
  obtain ⟨_,_,q⟩ := k
  exact (p.bilinear L q).curve

theorem smul {c : ℂ → ℂ} (p : Curve c) (h : Curve f) : Curve (fun t => c t • f t) := by
  obtain ⟨_,_,p⟩ := p
  obtain ⟨_,_,q⟩ := h
  exact (p.smul q).curve

theorem apply {A : ℂ → X →ₗ[ℂ] Y} (h : ∀ x, Curve (fun t => A t x))
    (p : Curve f) : Curve (fun t => A t (f t)) := by
  obtain ⟨_,_,q⟩ := p
  induction q with
  | const x => exact h x
  | succ x _ ih =>
    simp only [map_add,map_smul]
    exact (h _).add (id.smul ih)

theorem vanishing_all (h : Curve f) (e : ∀ᶠ t in cofinite, f t = 0) :
    ∀ t, f t = 0 := by
  obtain ⟨_,_,p⟩ := h
  exact p.vanishing_all e

theorem generic_ne (h : Curve f) {a : ℂ} (nz : f a ≠ 0) : ∀ᶠ t in cofinite, f t ≠ 0 := by
  obtain ⟨n,v,p⟩ := h
  induction n generalizing v with
  | zero => exact Eventually.of_forall (fun t e => nz (by rw [p.at_zero a,← p.at_zero t,e]))
  | succ _ ih =>
    by_cases hv : v = 0
    · subst v
      obtain ⟨w,g⟩ := p.lower
      exact ih w g
    obtain ⟨l,nl,_⟩ := Submodule.exists_le_ker_of_notMem (v := v) (p := (⊥ : Submodule ℂ X)) hv
    obtain ⟨P,nP,_,hp⟩ := (p.map l).scalar nl
    have t : ∀ᶠ x in cofinite, ¬ P.IsRoot x :=
      eventually_cofinite.mpr (by simpa only [not_not] using Polynomial.finite_setOfPred_isRoot nP)
    filter_upwards [t] with x hx
    intro e
    exact hx (by rw [Polynomial.IsRoot,hp,e,map_zero])

end Curve

theorem separate {v : X} (nv : v ≠ 0) : ∃ l : X →ₗ[ℂ] ℂ, l v ≠ 0 := by
  obtain ⟨l,nl,_⟩ := Submodule.exists_le_ker_of_notMem
    (v := v) (p := (⊥ : Submodule ℂ X)) nv
  exact ⟨l,nl⟩

theorem basic_section [FiniteDimensional ℂ X] {A : ℂ → X →ₗ[ℂ] Y}
    (h : ∀ x, Curve (fun t => A t x)) (bad : ∀ᶠ t in cofinite, ¬Function.Injective (A t)) :
    ∃ f : ℂ → X, Curve f ∧ (∀ᶠ t in cofinite, f t ≠ 0) ∧ ∀ᶠ t in cofinite, A t (f t) = 0 := by
  suffices ∀ d : ℕ, finrank ℂ X ≤ d →
      ∃ f : ℂ → X, Curve f ∧ (∀ᶠ t in cofinite, f t ≠ 0) ∧ ∀ᶠ t in cofinite, A t (f t) = 0 from
    this _ le_rfl
  intro d
  induction d generalizing X with
  | zero =>
    intro hd
    have : Subsingleton X := finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
    obtain ⟨t,q⟩ := bad.exists
    exact False.elim (q fun _ _ _ => Subsingleton.elim _ _)
  | succ d ih =>
    intro hd
    by_cases zero : ∀ x t, A t x = 0
    · obtain ⟨t,q⟩ := bad.exists
      rw [injective_iff_map_eq_zero] at q
      push Not at q
      obtain ⟨x,_,nx⟩ := q
      exact ⟨_,Curve.const x,Eventually.of_forall fun _ => nx,Eventually.of_forall (zero x)⟩
    push Not at zero
    obtain ⟨x,a,nx⟩ := zero
    obtain ⟨l,nl⟩ := separate nx
    let s := fun t => l (A t x)
    have r : Curve s := (h x).map l
    have ns : ∀ᶠ t in cofinite, s t ≠ 0 := r.generic_ne (a := a) nl
    let W := LinearMap.ker (l.comp (A a))
    have mw : x ∉ W := nl
    have wd : finrank ℂ W ≤ d := by
      have e : W ≠ ⊤ := fun q => mw (by rw [q]; trivial)
      have p := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr e)
      rw [finrank_top] at p
      omega
    let H (t : ℂ) := s t • W.subtype - ((l.comp (A t)).domRestrict W).smulRight x
    let B (t : ℂ) := (A t).comp (H t)
    have e (t : ℂ) (w : W) : H t w = s t • w.val - l (A t w.val) • x := rfl
    have k (w : W) : Curve (fun t => H t w) :=
      (r.smul (Curve.const w.val)).sub (((h w.val).map l).smul (Curve.const x))
    have q (w : W) : Curve (fun t => B t w) := Curve.apply (A := A) h (k w)
    have bw : ∀ᶠ t in cofinite, ¬Function.Injective (B t) := by
      filter_upwards [ns,bad] with t nt fail
      rw [injective_iff_map_eq_zero] at fail
      push Not at fail
      obtain ⟨u,hu,nu⟩ := fail
      let c := (s a)⁻¹ * l (A a u)
      have hc : l (A a u) = c * s a := by
        dsimp only [c]
        rw [mul_comm (s a)⁻¹, mul_assoc,inv_mul_cancel₀ (show s a ≠ 0 from nl),mul_one]
      let w : W := ⟨u - c • x, by
        change l (A a (u-c • x)) = 0
        rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,hc,sub_eq_zero]
        ⟩
      have ew : H t w = s t • u := by
        rw [e]
        change s t • (u-c • x) - l (A t (u-c • x)) • x = _
        rw [map_sub,map_smul,hu,map_sub,map_zero,map_smul,zero_sub,neg_smul,
          smul_sub,← smul_assoc,smul_eq_mul,mul_comm (s t)]
        change s t • u - (c * s t) • x - -((c * s t) • x) = _
        abel
      intro inj
      have z : w = 0 := inj (show B t w = B t 0 by
        rw [map_zero]
        change A t (H t w) = 0
        rw [ew,map_smul,hu,smul_zero])
      exact smul_ne_zero nt nu (ew.symm.trans (by rw [z,map_zero]))
    obtain ⟨f,p,nf,cf⟩ := ih q bw wd
    refine ⟨_,Curve.apply k p,?_,cf⟩
    filter_upwards [ns,nf] with t nt ft
    intro z
    rw [e] at z
    have eq := sub_eq_zero.mp z
    have b := W.smul_mem (s t) (f t).property
    rw [eq] at b
    have hz : l (A t (f t).val) = 0 := by
      by_contra nn
      exact mw ((W.smul_mem_iff nn).mp b)
    rw [hz,zero_smul] at eq
    exact ft (Subtype.ext ((smul_eq_zero.mp eq).resolve_left nt))

/-- A moving linear kernel has a polynomial representative with no zero,
including at the point at infinity in its exact degree. -/
theorem primitive [FiniteDimensional ℂ X] {A : ℂ → X →ₗ[ℂ] Y}
    (h : ∀ x, Curve (fun t => A t x)) (bad : ∀ᶠ t in cofinite, ¬Function.Injective (A t)) :
    ∃ (u : ℂ → X) (d : ℕ) (v : X), Runs u d v ∧ v ≠ 0 ∧
      (∀ t, u t ≠ 0) ∧ ∀ t, A t (u t) = 0 := by
  obtain ⟨f,⟨d,v,hf⟩,p,k⟩ := basic_section h bad
  clear bad
  induction d generalizing f v with
  | zero =>
    have a : v ≠ 0 := by
      obtain ⟨t,e⟩ := p.exists
      rwa [← hf.at_zero t]
    exact ⟨_,_,_,hf,a,fun t => hf.at_zero t ▸ a,(Curve.apply h hf.curve).vanishing_all k⟩
  | succ d ih =>
    by_cases z : v = 0
    · subst v
      obtain ⟨w,g⟩ := hf.lower
      exact ih f w g p k
    by_cases e : ∀ t, f t ≠ 0
    · exact ⟨_,_,_,hf,z,e,(Curve.apply h hf.curve).vanishing_all k⟩
    push Not at e
    obtain ⟨a,ha⟩ := e
    obtain ⟨g,q,s⟩ := hf.diff a
    have eq (t) : f t = (t-a) • g t := by simpa only [ha,sub_zero] using s t
    refine ih g v q ?_ ?_
    · filter_upwards [p] with t np
      intro r
      exact np (by rw [eq,r,smul_zero])
    · filter_upwards [eventually_cofinite_ne a,k] with t ht kt
      rw [eq,map_smul] at kt
      exact (smul_eq_zero.mp kt).resolve_left (sub_ne_zero.mpr ht)

end Rank41.Extn

#print axioms Rank41.Extn.primitive
