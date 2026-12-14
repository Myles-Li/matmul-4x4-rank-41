import PolesSpan

/-! # Differentiating a second constraint through jumps of the first kernel -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Motion Filter


open Poles Extn
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]

theorem anchored (A : V →ₗ[ℂ] X →ₗ[ℂ] Y) (D : V →ₗ[ℂ] X →ₗ[ℂ] Z)
    (h : finrank ℂ Y < finrank ℂ X) (b : V) (db : finrank ℂ (LinearMap.ker (A b)) = 1)
    (both : ∀ a, ∃ u, u ≠ 0 ∧ A a u = 0 ∧ D a u = 0)
    {P : V → Prop} (g : General P) :
    ∃ (a : V) (f : ℂ → X) (d : ℕ) (v : X), P a ∧ Runs f d v ∧ v ≠ 0 ∧
      A b v = 0 ∧ D b v = 0 ∧ (∀ t, f t ≠ 0) ∧ (∀ t, A (a+t • b) (f t) = 0) ∧
      (∀ t, D (a+t • b) (f t) = 0) ∧ ∀ t c, ∃ w, D (a+t • b) w + D c (f t) = 0 := by
  let m := finrank ℂ Y
  obtain ⟨a,ha,high⟩ := move_affine ((constantPart m).comp D) (rising m (D b)) g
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
  have keep : ∀ᶠ t : ℂ in cofinite, (D a + t • D b) (f t) = 0 := by
    have active := (neg_injective (G := ℂ)).tendsto_cofinite.eventually
      (keep_rank (A b) (A a))
    filter_upwards [active] with t ht
    simp only [neg_smul,sub_neg_eq_add] at ht
    rw [← map_smul,← map_add] at ht ⊢
    have lt : finrank ℂ (LinearMap.ker (A (a + t • b))) ≤ 1 := by
      have l := (A (a + t • b)).finrank_range_add_finrank_ker
      have r := (A b).finrank_range_add_finrank_ker
      unfold rk at ht
      omega
    obtain ⟨u,nu,au,du⟩ := both (a+t • b)
    have lower := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show u ∈ LinearMap.ker (A (a+t • b)) from au))
    rw [finrank_span_singleton nu] at lower
    exact contained_kernel (le_antisymm lt lower) (U := LinearMap.ker (D (a+t • b))) du au nu
      (show f t ∈ LinearMap.ker (A (a+t • b)) from LinearMap.mem_ker.mpr
        (by rw [map_add,map_smul,all]))
  have j : Runs (fun t => (D a + t • D b) (f t)) (d+1) (D b v) := by
    have l := ((w.map (D a)).bump).add (Runs.succ 0 (w.map (D b)))
    simpa only [zero_add,LinearMap.add_apply,LinearMap.smul_apply] using l
  have ok := j.vanishing_all keep
  refine ⟨a,f,d,v,ha,w,nv,q.vanishing k,j.vanishing keep,nf,
    fun t => by rw [map_add,map_smul,all],fun t => by rw [map_add,map_smul,ok],?_⟩
  have mbr : f ∈ bounded X m := by
    rcases dm.eq_or_lt with e|e
    · rw [e] at w
      exact ⟨_,w⟩
    exact ⟨_,w.pad e⟩
  let y : bounded X m := ⟨f,mbr⟩
  have z : pencil m (D a) (D b) y = 0 := Subtype.ext (funext ok)
  intro t c
  obtain ⟨u,hu⟩ := high c y z
  have a₁ : (D a + t • D b) (u.val t) = D c (f t) := congrFun (congrArg Subtype.val hu) t
  exact ⟨-(u.val t),by rw [map_add,map_smul,map_neg,a₁,neg_add_cancel]⟩


end Rank41.Minor

#print axioms Rank41.Minor.anchored
