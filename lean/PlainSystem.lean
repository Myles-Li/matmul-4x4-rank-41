import PlainTests

/-! # Symmetric arrays associated with a two-dimensional pencil -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

namespace Pencil2
variable {X E Z D : Type}
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
    [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D]

def spreadOf (F : X →ₗ[ℂ] E →ₗ[ℂ] Z) (W : Submodule ℂ X) : Submodule ℂ Z :=
  Submodule.span ℂ {z | ∃ x ∈ W, ∃ e, F x e = z}

section
variable {F : X →ₗ[ℂ] E →ₗ[ℂ] Z} {W W' : Submodule ℂ X}

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ E] [FiniteDimensional ℂ Z] in
theorem spread_mem {x : X} (h : x ∈ W) (e : E) : F x e ∈ spreadOf F W :=
  Submodule.subset_span ⟨_,h,_,rfl⟩

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ E] [FiniteDimensional ℂ Z] in
theorem spread_le {B : Submodule ℂ Z} (h : ∀ x ∈ W, ∀ e, F x e ∈ B) :
    spreadOf F W ≤ B := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,m,e,rfl⟩
  exact h x m e

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ E] [FiniteDimensional ℂ Z] in
theorem spread_mono (F : X →ₗ[ℂ] E →ₗ[ℂ] Z) (h : W ≤ W') : spreadOf F W ≤ spreadOf F W' :=
  spread_le fun _ m e => spread_mem (h m) e

end

structure System (X E Z D : Type)
    [AddCommGroup X] [Module ℂ X] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup D] [Module ℂ D] where
  F : X →ₗ[ℂ] E →ₗ[ℂ] Z
  R : X →ₗ[ℂ] D →ₗ[ℂ] E
  S : Submodule ℂ (D →ₗ[ℂ] Z)
  fourteen : finrank ℂ X = 14
  two : finrank ℂ E = 2
  enough : 12 ≤ finrank ℂ (spreadOf F ⊤)
  single : ∀ e : E, e ≠ 0 → 10 ≤ finrank ℂ (LinearMap.range (F.flip e))
  symm : ∀ x y, (F x).comp (R y) + (F y).comp (R x) ∈ S

namespace System
variable (s : System X E Z D)

abbrev W := LinearMap.ker s.R
abbrev Y := spreadOf s.F s.W
abbrev q := finrank ℂ (LinearMap.range s.R)
abbrev size := finrank ℂ s.S

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ Z] [FiniteDimensional ℂ D] in
theorem count : s.q + finrank ℂ s.W = 14 :=
  s.R.finrank_range_add_finrank_ker.trans s.fourteen

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ E] [FiniteDimensional ℂ Z]
    [FiniteDimensional ℂ D] in
theorem mixed {x : X} (m : x ∈ s.W) (y : X) : (s.F x).comp (s.R y) ∈ s.S := by
  have h := s.symm x y
  rwa [LinearMap.mem_ker.mp m,LinearMap.comp_zero,add_zero] at h

def cut (b : D →ₗ[ℂ] ℂ) : System X E Z (LinearMap.ker b) where
  F := s.F
  R := ((LinearMap.ker b).subtype.lcomp ℂ E).comp s.R
  S := s.S.map ((LinearMap.ker b).subtype.lcomp ℂ Z)
  fourteen := s.fourteen
  two := s.two
  enough := s.enough
  single := s.single
  symm x y := ⟨_,s.symm x y,by rw [map_add]; rfl⟩

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ E] [FiniteDimensional ℂ Z]
    [FiniteDimensional ℂ D] in
theorem cut_le (b : D →ₗ[ℂ] ℂ) : s.W ≤ (s.cut b).W := by
  intro x h
  change ((LinearMap.ker b).subtype.lcomp ℂ E) (s.R x) = 0
  rw [LinearMap.mem_ker.mp h,map_zero]

omit [FiniteDimensional ℂ X] [FiniteDimensional ℂ E] [FiniteDimensional ℂ Z]
    [FiniteDimensional ℂ D] in
theorem more (b : D →ₗ[ℂ] ℂ) : s.Y ≤ (s.cut b).Y :=
  spread_mono s.F (s.cut_le b)

end System

end Pencil2

end Rank41.Twv

#print axioms Rank41.Twv.Pencil2.System.count
#print axioms Rank41.Twv.Pencil2.System.mixed
