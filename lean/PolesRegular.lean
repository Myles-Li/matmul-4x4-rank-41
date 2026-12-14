import PolesHorner

/-! # Degree comparison by local divisibility -/

noncomputable section
namespace Rank41.Poles
open Module Motion Extn Filter


/-- A rational function which can be written with a nonvanishing denominator
in a neighborhood of each finite parameter. -/
def Regular (p q : ℂ → ℂ) := ∀ a : ℂ,
  ∃ r s : ℂ → ℂ, Curve r ∧ Curve s ∧ r a ≠ 0 ∧
    ∀ᶠ t in cofinite, p t * r t = q t * s t

theorem Regular.zero {p q : ℂ → ℂ} (h : Regular p q) (hp : Curve p) (hq : Curve q)
    {a : ℂ} (z : q a = 0) : p a = 0 := by
  obtain ⟨r,s,u,v,n,e⟩ := h a
  have c := (hp.smul u).sub (hq.smul v)
  have k := c.vanishing_all (e.mono fun _ f => sub_eq_zero.mpr f) a
  simp only [smul_eq_mul,z,zero_mul,sub_zero] at k
  exact (mul_eq_zero.mp k).resolve_right n

theorem Regular.cancel {p q f g : ℂ → ℂ} (h : Regular p q) {a : ℂ}
    (u : ∀ t, p t = (t-a) • f t) (v : ∀ t, q t = (t-a) • g t) :
    Regular f g := by
  intro x
  obtain ⟨r,s,hr,hs,nr,e⟩ := h x
  refine ⟨r,s,hr,hs,nr,?_⟩
  filter_upwards [e,eventually_cofinite_ne a] with t ht nt
  rw [u,v,smul_eq_mul,smul_eq_mul,mul_assoc,mul_assoc] at ht
  exact mul_left_cancel₀ (sub_ne_zero.mpr nt) ht

theorem Regular.degree {p q : ℂ → ℂ} (h : Regular p q)
    {x y : ℂ} {m d : ℕ} (hp : Runs p m x) (hq : Runs q d y)
    (np : ∃ t, p t ≠ 0) (ny : y ≠ 0) : d ≤ m := by
  induction d generalizing p q x m with
  | zero => omega
  | succ d ih =>
    obtain ⟨a,z⟩ := hq.root (by omega) LinearMap.id ny
    change q a = 0 at z
    have w := h.zero hp.curve hq.curve z
    cases m with
    | zero =>
      obtain ⟨x,nx⟩ := np
      exact False.elim (nx ((hp.at_zero x).trans ((hp.at_zero a).symm.trans w)))
    | succ m =>
      obtain ⟨f,hf,ef⟩ := hp.diff a
      obtain ⟨g,hg,eg⟩ := hq.diff a
      have k (t) : p t = (t-a) • f t := by simpa only [w,sub_zero] using ef t
      have l (t) : q t = (t-a) • g t := by simpa only [z,sub_zero] using eg t
      obtain ⟨t,nt⟩ := np
      exact Nat.succ_le_succ (ih (h.cancel k l) hf hg
        ⟨t,fun e => nt ((k t).trans (by rw [e,smul_zero]))⟩)

end Rank41.Poles

#print axioms Rank41.Poles.Regular.degree

