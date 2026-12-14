import RankControl

/-! # Exchanging two linear families over a two-dimensional space -/

noncomputable section
namespace Rank41.Exchange
open Module Matrix Rank41.Incidence

variable {A T B : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    (d : A →ₗ[ℂ] T →ₗ[ℂ] V) (h : A →ₗ[ℂ] B →ₗ[ℂ] T)

def Symm : Prop := ∀ x y v, d x (h y v) = d y (h x v)

abbrev col (v : B) : A →ₗ[ℂ] T := (LinearMap.applyₗ v).comp h

omit [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ T] in
theorem kills (e : Symm d h) (v : B) (x : A) (z : col h v x = 0) :
    LinearMap.range (col h v) ≤ LinearMap.ker (d x) := by
  rintro _ ⟨y,rfl⟩
  change d x (h y v) = 0
  rw [e x y v,show h x v = 0 from z,map_zero]

omit [FiniteDimensional ℂ B] in
theorem col_bound (t : finrank ℂ T = 2) (e : Symm d h) (v : B) :
    rk d + 3 * rk (col h v) ≤ 8 := by
  have b := rk_restrict (col h v) d
  have c := rk_vanish (d.domRestrict (LinearMap.ker (col h v)))
    (LinearMap.range (col h v)) (fun x => kills d h e v x.val x.property)
  have a := Submodule.finrank_le (LinearMap.range (col h v))
  rw [t] at a
  rw [t,show finrank ℂ V = 4 by simp [V,V4]] at c
  unfold rk at *
  omega

omit [FiniteDimensional ℂ B] in
theorem common_line (t : finrank ℂ T = 2) (e : Symm d h) (big : 3 ≤ rk d)
    {v : B} (pos : 0 < rk (col h v)) (u : B) :
    LinearMap.range (col h u) ≤ LinearMap.range (col h v) := by
  let S := LinearMap.range (col h v) ⊔ LinearMap.range (col h u)
  have a := col_bound d h t e v
  have b := col_bound d h t e u
  suffices dim : finrank ℂ S ≤ 1 by
    have le : LinearMap.range (col h v) ≤ S := le_sup_left
    have eq := Submodule.eq_of_le_of_finrank_le le (by unfold rk at pos; omega)
    exact (show LinearMap.range (col h u) ≤ S from le_sup_right).trans eq.ge
  by_contra! large
  have ub := Submodule.finrank_le S
  have all : S = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have rr : rk d ≤ rk ((col h v).prod (col h u)) := by
    apply rk_mono
    intro x hx
    have z : S ≤ LinearMap.ker (d x) := sup_le
      (kills d h e v x (congrArg Prod.fst hx)) (kills d h e u x (congrArg Prod.snd hx))
    apply LinearMap.ext
    intro w
    exact z (by rw [all]; trivial)
  have rp := rk_prod (col h v) (col h u)
  omega

theorem separates (t : finrank ℂ T = 2) (big : 5 ≤ rk d) {w : T}
    (hz : ∀ x, d x w = 0) : w = 0 := by
  by_contra ne
  have c := rk_vanish d (Submodule.span ℂ {w}) (fun x =>
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hz x)))
  rw [t,finrank_span_singleton ne,show finrank ℂ V = 4 by simp [V,V4]] at c
  omega

omit [FiniteDimensional ℂ B] in
theorem bound (t : finrank ℂ T = 2) (e : Symm d h) (big : 3 ≤ rk d)
    (sep : ∀ w, (∀ x, d x w = 0) → w = 0) :
    rk h ≤ 1 ∧ (6 ≤ rk d → rk h = 0) := by
  by_cases z : ∀ x v, h x v = 0
  · have eq : h = 0 := by ext x v; exact z x v
    have e0 : rk h = 0 := by
      apply Submodule.finrank_eq_zero.mpr
      rw [eq]
      exact LinearMap.range_eq_bot.mpr rfl
    omega
  push Not at z
  obtain ⟨x,v,ne⟩ := z
  have pos : 0 < rk (col h v) := by
    apply Nat.pos_of_ne_zero
    intro e0
    have bad := Submodule.finrank_eq_zero.mp e0
    have hv : h x v ∈ LinearMap.range (col h v) := ⟨x,rfl⟩
    rw [bad,Submodule.mem_bot] at hv
    exact ne hv
  have r : rk h ≤ rk (col h v) := by
    apply rk_mono
    intro y hy
    apply LinearMap.ext
    intro u
    apply sep
    intro a
    rw [e]
    exact kills d h e v y hy (common_line d h t e big pos u ⟨a,rfl⟩)
  have a := col_bound d h t e v
  omega

end Rank41.Exchange

#print axioms Rank41.Exchange.bound
