import CarryRows
import MovingPanel

/-! # Realizing independent rows modulo the final error space -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil

abbrev Channel := V →ₗ[ℂ] (Mat4 ⧸ r.errors)
abbrev Source := r.activeSpace × ℂ × ℂ

def splice (h : V) : Mat4 →ₗ[ℂ] r.Channel :=
  ((r.errors.mkQ.comp (colOuter h)).compRight ℂ).comp applyMat

theorem splice_apply (h : V) (M : Mat4) (z : V) :
    r.splice h M z = r.errors.mkQ (vecMulVec (M *ᵥ z) h) := rfl

def route (a : V) : r.activeSpace →ₗ[ℂ] r.Channel :=
  ((r.errors.mkQ.comp (out r.F)).compRight ℂ).comp ((r.mixed a).domRestrict r.activeSpace)

theorem route_apply (a : V) (w : r.activeSpace) (z : V) :
    r.route a w z = r.errors.mkQ (out r.F (r.mixed a w.val z)) := rfl

def bundle (a : V) : r.Source →ₗ[ℂ] r.Channel :=
  (r.route a).coprod
    (((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (r.splice a (vecMulVec r.d r.y))).coprod
      ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (r.splice a (vecMulVec r.e r.y))))

theorem bundle_apply (a : V) (w : r.activeSpace) (s t : ℂ) :
    r.bundle a (w,s,t) = r.route a w +
      (s • r.splice a (vecMulVec r.d r.y) + t • r.splice a (vecMulVec r.e r.y)) := rfl

theorem routed (a : V) {M : Mat4} (m : Respects r.F r.X M) :
    r.route a ⟨r.face M,r.face_mem m⟩ = r.splice a M := by
  apply LinearMap.ext
  intro z
  rw [route_apply,splice_apply,r.mixed_face]

theorem all_first (g : r.Covered) (a : V) (M : Mat4) :
    ∃ w : r.activeSpace, r.bundle a (w,r.A M,r.N M) = r.splice a M := by
  have off := g _ (r.adjust_A M) (r.adjust_N M)
  refine ⟨⟨_,r.face_mem off⟩,?_⟩
  rw [bundle_apply,r.routed a off,adjust_eq,map_sub,map_sub,map_smul,map_smul]
  abel

def gained (a : V) : Submodule ℂ V where
  carrier := {u | ∀ M, r.splice u M ∈ LinearMap.range (r.bundle a)}
  zero_mem' := by
    intro M
    have e : r.splice 0 M = 0 := by
      apply LinearMap.ext
      intro z
      rw [splice_apply,vecMulVec_zero,map_zero,LinearMap.zero_apply]
    rw [e]
    exact Submodule.zero_mem _
  add_mem' {u v} h k := by
    intro M
    have e : r.splice (u+v) M = r.splice u M + r.splice v M := by
      apply LinearMap.ext
      intro z
      rw [LinearMap.add_apply,splice_apply,splice_apply,splice_apply,vecMulVec_add,map_add]
    rw [e]
    exact Submodule.add_mem _ (h M) (k M)
  smul_mem' t u h := by
    intro M
    have e : r.splice (t • u) M = t • r.splice u M := by
      apply LinearMap.ext
      intro z
      rw [LinearMap.smul_apply,splice_apply,splice_apply,vecMulVec_smul,map_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (h M)

theorem gain_base (g : r.Covered) (a : V) : a ∈ r.gained a := by
  intro M
  obtain ⟨w,e⟩ := r.all_first g a M
  exact ⟨_,e⟩

theorem carrying {a u : V} (h : r.Carries a u r.errors) (M : Mat4)
    (m : Respects r.F r.X M) : r.splice u M ∈ LinearMap.range (r.bundle a) := by
  obtain ⟨w,f,k⟩ := h M m
  refine ⟨(⟨w,f⟩,0,0),?_⟩
  rw [bundle_apply,zero_smul,zero_smul,zero_add,add_zero]
  apply LinearMap.ext
  intro z
  rw [route_apply,splice_apply,← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (k z)

theorem splice_link {u v : V} (h : (u,v) ∈ r.E) (t : V) :
    r.splice u (vecMulVec r.p t) = r.splice v (vecMulVec r.x t) := by
  apply LinearMap.ext
  intro z
  rw [splice_apply,splice_apply,outer_apply,outer_apply,smul_vecMulVec,smul_vecMulVec,
    ← sub_eq_zero,← map_sub,← smul_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (r.errors.smul_mem _ ((r.advance_has _) (r.from_E h)))

theorem gain_next (g : r.Strong) {a u v : V} (e : (u,v) ∈ r.E)
    (h : u ∈ r.gained a) (c : r.Carries a v r.errors) : v ∈ r.gained a := by
  intro M
  obtain ⟨i,j,d⟩ := g.row
  obtain ⟨t,ht⟩ := d.onto (r.A M,r.N M)
  have m : Respects r.F r.X (M - vecMulVec r.x t) :=
    g.cov _ (by rw [map_sub,show r.A (vecMulVec r.x t) = r.A M from congrArg Prod.fst ht,sub_self])
      (by rw [map_sub,show r.N (vecMulVec r.x t) = r.N M from congrArg Prod.snd ht,sub_self])
  have k := r.carrying c _ m
  rw [map_sub,← r.splice_link e] at k
  exact (Submodule.sub_mem_iff_left _ (h (vecMulVec r.p t))).mp k

end Rank41.Radial

#print axioms Rank41.Radial.gain_base
#print axioms Rank41.Radial.gain_next
