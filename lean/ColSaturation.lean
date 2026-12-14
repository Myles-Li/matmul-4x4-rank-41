import ColSection

/-! # The support where the full cost is attained -/

noncomputable section
namespace Rank41.Column
open Module Matrix Rank41.Incidence

open Restriction Pencil Radial

variable {ι X : Type} [Fintype ι] [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
variable {x R : X →ₗ[ℂ] V} {A : X →ₗ[ℂ] ι → ℂ} {W : (ι → ℂ) →ₗ[ℂ] Mat4}


variable {h : V} {B : V →ₗ[ℂ] ι → ℂ} {β : ι → ℂ}

structure Splitting (W : (ι → ℂ) →ₗ[ℂ] Mat4) (B : V →ₗ[ℂ] ι → ℂ)
    (β : ι → ℂ) (h : V) : Prop where
  nz : h ≠ 0
  square : ∀ a b, W (B a * B b) = 0
  cross : ∀ a, W (β * B a) = vecMulVec a h
  zero : W (β * β) = 0
  live : ∀ i, (∀ y, B y i = 0) → β i ≠ 0

namespace Splitting
variable (s : Splitting W B β h)
include s

omit [Fintype ι] in
theorem line : rowLine h ≤ LinearMap.range W := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,s.cross x⟩

theorem count : rk W + 4 ≤ Fintype.card ι := by
  have i (a : V) (m : B a = 0) : LinearMap.id (R := ℂ) a = 0 := by
    have p := s.cross a
    rw [m,mul_zero,map_zero] at p
    exact (vecMulVec_eq_zero.mp p.symm).resolve_right s.nz
  have k := square_start B LinearMap.id i (LinearMap.ker W)
    (fun x y => LinearMap.mem_ker.mpr (s.square x y))
  rw [rk,LinearMap.range_id,finrank_top,dimV] at k
  have d := W.finrank_range_add_finrank_ker
  rw [finrank_pi] at d
  exact (Nat.add_le_add_left k _).trans_eq d

theorem normalize (high : 6 ≤ rk W) (sz : Fintype.card ι ≤ 10) :
    ∃ a : V, ∀ i, B a i ≠ 0 := by
  obtain ⟨a,k⟩ := full_value B
  let D := (LinearMap.mulLeft ℂ (B a)).comp B
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x e
    have z : B x = 0 := by
      funext i
      exact (mul_eq_zero.mp (show B a i * B x i = 0 from congrFun e i)).elim (fun h => k i h x) id
    exact (vecMulVec_eq_zero.mp ((s.cross x).symm.trans (by rw [z,mul_zero,map_zero]))).resolve_right s.nz
  have sub : LinearMap.range D ≤ LinearMap.ker W := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (s.square a x)
  have eq : LinearMap.range D = LinearMap.ker W := by
    apply Submodule.eq_of_le_of_finrank_le sub
    rw [LinearMap.finrank_range_of_inj inj,dimV]
    have k := W.finrank_range_add_finrank_ker
    rw [finrank_pi] at k
    unfold rk at high
    omega
  obtain ⟨x,hx⟩ := eq.ge (LinearMap.mem_ker.mpr s.zero)
  refine ⟨a,fun i hi => ?_⟩
  have o : B a i * B x i = β i * β i := congrFun hx i
  rw [hi,zero_mul] at o
  exact mul_ne_zero (s.live i (k i hi)) (s.live i (k i hi)) o.symm

variable [DecidableEq ι]

theorem equality (high : 6 ≤ rk W) (sz : Fintype.card ι ≤ 10) :
    (∀ i, β i ≠ 0) ∧ ∃ J : Finset ι, 6 ≤ J.card ∧
      ∀ i ∈ J, W (Pi.single i 1) ∈ rowLine h := by
  obtain ⟨a,k⟩ := s.normalize high sz
  let c := B a
  let m := LinearMap.mulLeft ℂ c⁻¹
  let U := W.comp (LinearMap.mulLeft ℂ (c*c))
  have restore (x y : ι → ℂ) : U (m x * m y) = W (x*y) := by
    apply congrArg W
    funext i
    change c i * c i * ((c i)⁻¹ * x i * ((c i)⁻¹ * y i)) = x i * y i
    have f : c i ≠ 0 := k i
    field_simp
  have top : LinearMap.range W ≤ LinearMap.range U := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,by rw [restore x 1,mul_one]⟩
  have unit : (1 : ι → ℂ) ∈ LinearMap.range (m.comp B) :=
    ⟨a,funext fun i => inv_mul_cancel₀ (k i)⟩
  obtain ⟨n,J,p,q⟩ := weighted_algebra U (m.comp B) (m β) h s.nz unit
    (fun x y => (restore _ _).trans (s.square x y)) (fun x => (restore _ _).trans (s.cross x))
    ((restore _ _).trans s.zero) sz (high.trans (Submodule.finrank_mono top))
  refine ⟨fun i t => n i (show (c i)⁻¹ * β i = 0 by rw [t,mul_zero]),J,p,?_⟩
  intro i hi
  obtain ⟨x,g⟩ := q i hi
  have eq : (c*c) * Pi.single i 1 = (c i * c i) • (Pi.single i 1 : ι → ℂ) := by
    funext j
    by_cases a : j = i
    · subst j; simp
    simp [a]
  change W ((c*c)*Pi.single i 1) = _ at g
  rw [eq,map_smul] at g
  apply ((rowLine h).smul_mem_iff (mul_ne_zero (k i) (k i))).mp
  rw [g]
  exact rowLine_mem _ _

end Splitting

end Rank41.Column

#print axioms Rank41.Column.Splitting.equality
