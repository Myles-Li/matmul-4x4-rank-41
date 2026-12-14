import CubRecords

/-! # Specializing the quotient to an arbitrary point of a line -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

open Extn Filter

theorem small_specializes {A : ℂ → End ℂ V} (a : ∀ v, Curve (fun t => A t v))
    (q : ∀ᶠ t in cofinite, rk (A t) ≤ 1) : rk (A 0) ≤ 1 := by
  by_cases h : A 0 = 0
  · rw [rk,h,LinearMap.range_zero,finrank_bot]
    decide
  obtain ⟨u,hu⟩ : ∃ u, A 0 u ≠ 0 := by
    by_contra! z
    exact h (LinearMap.ext z)
  obtain ⟨l,nl⟩ := separate hu
  refine le_trans (Submodule.finrank_mono ?_) (dim_ray (A 0 u))
  rintro _ ⟨v,rfl⟩
  have c := (((a u).map l).smul (a v)).sub (((a v).map l).smul (a u))
  have e : ∀ᶠ t in cofinite, l (A t u) • A t v - l (A t v) • A t u = 0 := by
    filter_upwards [q,(a u).generic_ne (a := 0) hu] with t ht ne
    have eq := Submodule.eq_of_le_of_finrank_le
      (show ray (A t u) ≤ LinearMap.range (A t) from
        (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨_,rfl⟩)
      (ht.trans (finrank_span_singleton ne).ge)
    obtain ⟨z,m⟩ := Submodule.mem_span_singleton.mp (eq.ge ⟨v,rfl⟩)
    rw [← m,map_smul,smul_assoc,smul_comm,sub_self]
  exact ((ray _).smul_mem_iff nl).mp (Submodule.mem_span_singleton.mpr
    ⟨_,(sub_eq_zero.mp (c.vanishing_all e 0)).symm⟩)

variable {r : Radial 40} {D : Submodule ℂ V} {z w : perp r.y}

structure Component (r : Radial 40) (D : Submodule ℂ V) : Prop where
  dim : finrank ℂ D = 2
  inside : D ≤ perp r.y
  all : ∀ z : perp r.y, z.val ∈ D → ¬ Function.Injective (r.cut z)

theorem Component.exists_at (a : Component r D) (h : Context r) :
    ∃ (z w : perp r.y) (x : r.E), At r D z w x := by
  obtain ⟨P⟩ := r.projection_exists h.dim
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show D ≠ ⊥ from fun e => by have b := a.dim; rw [e,finrank_bot] at b; contradiction)
  obtain ⟨w,p⟩ := basis_of (r := r) (z := ⟨z,a.inside hz⟩) a.dim a.inside hz
    (fun e => nz (congrArg Subtype.val e))
  obtain ⟨t,o⟩ := (p.regular h P).exists
  have q := a.all _ (p.points t).ends.1
  rw [injective_iff_map_eq_zero] at q
  push Not at q
  obtain ⟨x,e,n⟩ := q
  exact ⟨_,_,_,At.make (p.points t) h o n e⟩

theorem Component.support (a : Component r D) (h : Context r) :
    ∃ s : Finset (Fin 40), Disjoint s r.I ∧ finrank ℂ (ground r.F s) = 3 ∧
      freeInputs r.F s = columnsIn (ground r.F s) ∧ ground r.F s ⊓ perp r.y = D := by
  obtain ⟨z,w,x,p⟩ := a.exists_at h
  exact ⟨_,Finset.disjoint_left.mpr (fun i hi => ((r.missing_iff i).mp hi).2),p.dim,
    p.full_block.2,p.section_eq⟩

theorem Component.row (a : Component r D) (h : Context r) (P : r.Projection)
    (nz : z ≠ 0) (hz : z.val ∈ D) :
    ∃ u ∈ r.slots z, u ≠ 0 ∧ ∀ b ∈ ann D, rk (P.slices z u b) ≤ 1 := by
  obtain ⟨w,p⟩ := basis_of a.dim a.inside hz nz
  let Z (t : ℂ) := z+t • w
  have b (t) : ¬Function.Injective (r.cut (Z t)) := a.all _ (p.points t).ends.1
  have m (u : r.E) : Curve (fun t => r.cut (Z t) u) := by
    have k (t) : r.cut (Z t) u = r.cut z u + t • r.cut w u := by
      change array r (z+t • w) u = array r z u + t • array r w u
      rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
    simp only [k]
    exact Curve.line _ _
  obtain ⟨x,d,v,q,_,nx,f⟩ := primitive (X := ↥r.E) (Y := r.cokernel)
    (A := fun t => r.cut (Z t)) m (Eventually.of_forall b)
  have z0 : Z 0 = z := by unfold Z; rw [zero_smul,add_zero]
  have e : r.cut z (x 0) = 0 := by rw [← z0]; exact f 0
  refine ⟨_,r.slotmem.mpr ⟨_,r.cut_zero e⟩,r.first_ne nz (nx 0) e,?_⟩
  intro b hb
  let A (t) := family P (Z t) (x t) b
  have v0 : P.slices z (x 0).val.1 b = A 0 := by unfold A; rw [z0]; rfl
  rw [v0]
  apply small_specializes
  · intro u
    have k := (Runs.succ z (Runs.const w)).bilinear
      (Y := ↥r.E) (Z := V →ₗ[ℂ] End ℂ V) (family P) q
    exact (k.curve.map (LinearMap.applyₗ b)).map (LinearMap.applyₗ u)
  filter_upwards [p.regular h P] with t ht
  exact (At.make (p.points t) h ht (nx t) (f t)).slice_rank P hb

end Rank41.Cub

#print axioms Rank41.Cub.Component.row
#print axioms Rank41.Cub.Component.support
