import ExtnSpecial

/-! # Preserving the support and exclusion properties of a square -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence

open Radial Motion Pencil Filter Topology
variable {n : ℕ} {r : Radial n} {b : V}


theorem joint_rank {t : ℂ} {u : Words n} (m : u ∈ moving r b t) :
    rk ((tilt r b t).prod (pulseMap r b u)) ≤ 4 := by
  have p : rk (tilt r b t) ≤ 4 := (Submodule.finrank_le _).trans dimV.le
  refine le_trans (rk_mono ?_) p
  intro x e
  exact Prod.ext e (m.2 x e)

def Based (r : Radial n) (b : V) (S : Submodule ℂ (Words n)) :=
  ∃ w ∈ S, ∃ B ∈ r.onPlane b, B ≠ 0 ∧ diagonal (reads r b) w = r.shot b B ∧
    Nonempty (SquareOf (heat r b B))

theorem based_near (a : Good r b) (S : Submodule ℂ (Words n)) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ u ∈ moving r b t, u ≠ 0 → rk (pulse r b u) ≤ 1 →
      u ∈ S → Based r b S := by
  by_cases ok : Based r b S
  · exact Eventually.of_forall fun _ _ _ _ _ _ => ok
  let D := S ⊓ active r
  have h (u : Words n) (hu : bounded r b D 0 u) : u = 0 := by
    by_contra n
    obtain ⟨B,k,i,j⟩ := base_column a (small_origin hu.1.2 hu.2.2) n
    have v : rk (pulse r b u) ≤ 1 := hu.2.1
    unfold pulse at v
    rw [j] at v
    exact ok ⟨u,hu.1.1,B,k,i,j,get_square (a.plays k) v (a.ne k i)⟩
  filter_upwards [avoid_near (bounded r b D) (bounded_closed D)
    (fun _ _ c => bounded_scale c) h] with t ht
  intro u m n k i
  exact (n (ht u ⟨⟨i,m.1⟩,k,joint_rank m⟩)).elim

def trouble (r : Radial n) (b : V) (I : Set (Fin n)) : Submodule ℂ (Words n) where
  carrier := {u | LinearMap.range (diagonal (reads r b) u) ≤ r.thin b ⊔ mask I}
  zero_mem' := by
    rintro _ ⟨x,rfl⟩
    rw [show diagonal (reads r b) 0 x = 0 by ext; simp [diagonal_apply]]
    exact Submodule.zero_mem _
  add_mem' {u v} hu hv := by
    rintro _ ⟨x,rfl⟩
    have e : diagonal (reads r b) (u+v) x = diagonal (reads r b) u x + diagonal (reads r b) v x :=
      funext fun i => add_mul _ _ _
    rw [e]
    exact Submodule.add_mem _ (hu ⟨x,rfl⟩) (hv ⟨x,rfl⟩)
  smul_mem' c u hu := by
    rintro _ ⟨x,rfl⟩
    have e : diagonal (reads r b) (c • u) x = c • diagonal (reads r b) u x :=
      funext fun i => mul_assoc _ _ _
    rw [e]
    exact Submodule.smul_mem _ c (hu ⟨x,rfl⟩)

theorem clear_near (a : Good r b) (p : Flexible r b) :
    ∀ᶠ t in 𝓝 (0 : ℂ), ∀ u ∈ moving r b t, u ≠ 0 → rk (pulse r b u) ≤ 1 →
      Clear r b u := by
  filter_upwards [eventually_all.mpr (fun I => based_near a (trouble r b I))] with t h
  intro u m n k I ni l
  obtain ⟨w,g,B,f,e,d,_⟩ := h I u m n k l
  apply a.clear p f e I ni
  rw [diagonal_shot,← d]
  exact g

end Rank41.Extn

#print axioms Rank41.Extn.clear_near
