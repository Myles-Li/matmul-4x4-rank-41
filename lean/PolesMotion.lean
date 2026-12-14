import PeakRank
import PolesTrim

/-! # First variations at every point of a general pencil -/

noncomputable section
namespace Rank41.Poles
open Module Motion Extn Filter


open Rank41.Incidence
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y]

theorem move_affine (A : V →ₗ[ℂ] X →ₗ[ℂ] Y) (B : X →ₗ[ℂ] Y)
    {P : V → Prop} (g : General P) :
    ∃ a, P a ∧ ∀ c x, (A a + B) x = 0 → ∃ v, (A a + B) v = A c x := by
  let h (a : V) : Fin (finrank ℂ X + 1) :=
    ⟨_,Nat.lt_succ_of_le (A a + B).finrank_range_le⟩
  obtain ⟨_,⟨a,rfl⟩,high⟩ := Set.Finite.exists_maximal (Set.toFinite (Set.range h))
    ⟨_,0,rfl⟩
  have mx (b) : rk (A b + B) ≤ rk (A a + B) :=
    le_of_not_gt fun k => (not_le_of_gt k) (high ⟨b,rfl⟩ k.le)
  obtain ⟨b,hb⟩ := g.1
  have f := (inv_injective (G := ℂ)).tendsto_cofinite.eventually
    (keep_rank (A a + B) (A b))
  obtain ⟨t,hp,ne,up⟩ := ((g.2 b hb a).and ((eventually_cofinite_ne 0).and f)).exists
  let u := a - t • b
  have q : A b - t⁻¹ • (A a + B) = -t⁻¹ • (A u + B) := by
    simp only [u,map_sub,map_smul,neg_smul,smul_add,smul_sub,inv_smul_smul₀ ne]
    abel
  have lim (c) : rk (A c + B) ≤ rk (A u + B) := by
    apply (mx c).trans
    apply up.trans
    rw [q]
    exact Submodule.finrank_mono (by
      rintro _ ⟨x,rfl⟩
      exact ⟨-t⁻¹ • x,map_smul _ _ _⟩)
  refine ⟨u,hp,?_⟩
  intro c x e
  have l : ∀ᶠ d : ℂ in cofinite, rk (A c - d • (A u+B)) ≤ rk (A u+B) := by
    filter_upwards [eventually_cofinite_ne 0] with d nd
    have m : A c - d • (A u+B) = -d • (A (u-d⁻¹ • c) + B) := by
      simp only [map_sub,map_smul,neg_smul,smul_add,smul_sub,smul_inv_smul₀ nd]
      abel
    apply le_trans _ (lim (u-d⁻¹ • c))
    rw [m]
    exact Submodule.finrank_mono (by
      rintro _ ⟨v,rfl⟩
      exact ⟨-d • v,map_smul _ _ _⟩)
  exact vary_kernel _ _ l e

variable [FiniteDimensional ℂ Y]

theorem moving_section (A : V →ₗ[ℂ] X →ₗ[ℂ] Y)
    (h : finrank ℂ Y < finrank ℂ X) (b : V) {P : V → Prop} (g : General P) :
    ∃ (a : V) (f : ℂ → X) (d : ℕ) (v : X), P a ∧ Runs f d v ∧ v ≠ 0 ∧
      A b v = 0 ∧ (∀ t, f t ≠ 0) ∧ (∀ t, A (a+t • b) (f t) = 0) ∧
      ∀ t c, ∃ w, A (a+t • b) w + A c (f t) = 0 := by
  let m := finrank ℂ Y
  obtain ⟨a,ha,high⟩ := move_affine ((constantPart m).comp A) (rising m (A b)) g
  obtain ⟨x,nx,kx⟩ := free_polynomial (A a) (A b) h
  obtain ⟨_,e⟩ := x.property
  have nz : x.val ≠ 0 := fun t => nx (Subtype.ext t)
  have on (t) : (A a + t • A b) (x.val t) = 0 :=
    congrFun (congrArg Subtype.val kx) t
  obtain ⟨f,d,v,dm,w,nv,nf,k⟩ := trim (P := fun t u => (A a + t • A b) u = 0) e nz
    (Eventually.of_forall on) (fun _ _ _ ne m => by
      rw [map_smul] at m
      exact (smul_eq_zero.mp m).resolve_left ne)
  have q : Runs (fun t => (A a + t • A b) (f t)) (d+1) (A b v) := by
    have j := ((w.map (A a)).bump).add (Runs.succ 0 (w.map (A b)))
    simpa only [zero_add,LinearMap.add_apply,LinearMap.smul_apply] using j
  have all := q.vanishing_all k
  refine ⟨a,f,d,v,ha,w,nv,q.vanishing k,nf,fun t => ?_,?_⟩
  · rw [map_add,map_smul,all]
  have mbr : f ∈ bounded X m := by
    rcases dm.eq_or_lt with e|e
    · rw [e] at w
      exact ⟨_,w⟩
    exact ⟨_,w.pad e⟩
  let y : bounded X m := ⟨f,mbr⟩
  have z : pencil m (A a) (A b) y = 0 := Subtype.ext (funext all)
  intro t c
  obtain ⟨u,hu⟩ := high c y z
  have a₁ : (A a + t • A b) (u.val t) = A c (f t) := congrFun (congrArg Subtype.val hu) t
  exact ⟨-(u.val t),by rw [map_add,map_smul,map_neg,a₁,neg_add_cancel]⟩

end Rank41.Poles

#print axioms Rank41.Poles.move_affine
#print axioms Rank41.Poles.moving_section

