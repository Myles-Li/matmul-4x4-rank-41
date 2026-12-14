import PolesCover

/-! # Dividing a bounded scalar polynomial by linear factors -/

noncomputable section
namespace Rank41.Poles
open Module Motion Extn Filter


def LinearFactor (x : ℂ → ℂ) := ∃ a b : ℂ, b ≠ 0 ∧ ∀ t, x t = a+t*b

theorem LinearFactor.runs {x : ℂ → ℂ} (h : LinearFactor x) :
    ∃ c, c ≠ 0 ∧ Runs x 1 c := by
  obtain ⟨a,b,n,e⟩ := h
  exact ⟨b,n,(funext e).symm ▸ (Runs.succ a (Runs.const b))⟩

theorem LinearFactor.curve {x : ℂ → ℂ} (h : LinearFactor x) : Curve x := by
  obtain ⟨c,_,e⟩ := h.runs
  exact e.curve

theorem LinearFactor.nonzero {x : ℂ → ℂ} (h : LinearFactor x) :
    ∀ᶠ t in cofinite, x t ≠ 0 := by
  obtain ⟨c,n,e⟩ := h.runs
  exact nonzero_generic e n

theorem LinearFactor.extract {x p : ℂ → ℂ} {d : ℕ} {a : ℂ} (h : LinearFactor x)
    (hp : Runs p d a) (m : 1 ≤ d) (na : a ≠ 0) (k : ∀ t, x t = 0 → p t = 0) :
    ∃ (q : ℂ → ℂ) (b : ℂ), Runs q (d-1) b ∧ b ≠ 0 ∧ ∀ t, p t = q t * x t := by
  obtain ⟨u,v,n,e⟩ := h
  let s := -u/v
  have z : x s = 0 := by rw [e,show s = -u/v from rfl,div_mul_cancel₀ _ n,add_neg_cancel]
  have eq (t) : x t = (t-s)*v := by
    rw [e,sub_mul,show s * v = -u from div_mul_cancel₀ _ n]
    ring
  cases d with
  | zero => contradiction
  | succ d =>
    obtain ⟨f,hf,q⟩ := hp.diff s
    refine ⟨_,_,hf.map (v⁻¹ • LinearMap.id),mul_ne_zero (inv_ne_zero n) na,?_⟩
    intro t
    change p t = v⁻¹ * f t * x t
    have a := q t
    rw [k _ z,sub_zero,smul_eq_mul] at a
    rw [a,eq]
    field_simp

theorem divide_three {x y z p : ℂ → ℂ} {d : ℕ} {a : ℂ}
    (hx : LinearFactor x) (hy : LinearFactor y) (hz : LinearFactor z)
    (xy : ∀ t, y t = 0 → x t ≠ 0) (xz : ∀ t, z t = 0 → x t ≠ 0)
    (yz : ∀ t, z t = 0 → y t ≠ 0)
    (hp : Runs p d a) (m : 3 ≤ d) (na : a ≠ 0)
    (k : ∀ t, x t = 0 ∨ y t = 0 ∨ z t = 0 → p t = 0) :
    ∃ (q : ℂ → ℂ) (b : ℂ), Runs q (d-3) b ∧ b ≠ 0 ∧
      ∀ t, p t = q t * x t * y t * z t := by
  obtain ⟨f,c,r,n,e⟩ := hx.extract hp (by omega) na (fun t u => k t (.inl u))
  obtain ⟨g,c₁,s,n₁,e₁⟩ := hy.extract r (by omega) n (by
    intro t u
    have h := k t (.inr (.inl u))
    rw [e] at h
    exact (mul_eq_zero.mp h).resolve_right (xy t u))
  obtain ⟨l,c₂,v,n₂,e₂⟩ := hz.extract s (by omega) n₁ (by
    intro t u
    have h := k t (.inr (.inr u))
    rw [e,e₁] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (xz t u))).resolve_right (yz t u))
  refine ⟨l,c₂,v,n₂,fun t => ?_⟩
  rw [e,e₁,e₂]
  ring

end Rank41.Poles

#print axioms Rank41.Poles.divide_three

