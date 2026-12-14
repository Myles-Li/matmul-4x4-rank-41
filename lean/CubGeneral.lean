import CubPencil
import CubGeneric

/-! # General members of a projective line -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

open Extn Filter Motion

section
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y]

theorem eventual_rank (A B : X →ₗ[ℂ] Y) (a b : ℂ) :
    ∀ᶠ t : ℂ in cofinite, rk (a • A + b • B) ≤ rk (A+t • B) := by
  by_cases z : a = 0
  · filter_upwards [(neg_injective (G := ℂ)).tendsto_cofinite.eventually (keep_rank B A)] with t h
    rw [neg_smul,sub_neg_eq_add] at h
    rw [z,zero_smul,zero_add]
    exact (rk_mono (b := b • B) (a := B) (fun x hx => by
      rw [LinearMap.smul_apply,hx,smul_zero])).trans h
  have j : Function.Injective (fun t : ℂ => (b-a*t)⁻¹) :=
    fun x y h => mul_left_cancel₀ z (by
      have p : b-a*x = b-a*y := inv_injective h
      linear_combination -p)
  filter_upwards [j.tendsto_cofinite.eventually (keep_rank (a • A + b • B) B),
    eventually_cofinite_ne (b/a)] with t h nt
  refine h.trans (rk_mono ?_)
  intro x hx
  have e : b-a*t ≠ 0 := sub_ne_zero.mpr (fun e => nt ((eq_div_iff z).mpr
    ((mul_comm _ _).trans e.symm)))
  have k : A x = -(t • B x) := eq_neg_of_add_eq_zero_left hx
  rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.smul_apply,LinearMap.smul_apply,k,smul_neg,smul_smul,
    neg_add_eq_sub,← sub_smul,inv_smul_smul₀ e,sub_self]

theorem eventually_injective (A B : X →ₗ[ℂ] Y)
    (h : ∃ t : ℂ, Function.Injective (A+t • B)) :
    ∀ᶠ t : ℂ in cofinite, Function.Injective (A+t • B) := by
  obtain ⟨u,hu⟩ := h
  filter_upwards [eventual_rank A B 1 u] with t k
  rw [one_smul,rk,rk,LinearMap.finrank_range_of_inj hu] at k
  have q := (A+t • B).finrank_range_add_finrank_ker
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

end

variable {r : Radial 40} {D : Submodule ℂ V} {z w : perp r.y}

structure Along (D : Submodule ℂ V) (z w : perp r.y) : Prop where
  nz : z.val ≠ 0
  nw : w.val ∉ ray z.val
  eq : D = ray z.val ⊔ ray w.val

theorem basis_of (p : finrank ℂ D = 2) (l : D ≤ perp r.y)
    (hz : z.val ∈ D) (nz : z ≠ 0) : ∃ w, Along (r := r) D z w := by
  have a : z.val ≠ 0 := fun e => nz (Subtype.ext e)
  obtain ⟨u,hu,nu⟩ := away p.ge a
  have k : ray z.val ⊔ ray u ≤ D := sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hu)
  have dim := Submodule.finrank_lt_finrank_of_lt (show ray z.val < ray z.val ⊔ ray u from
    lt_of_le_of_ne le_sup_left (fun e => nu ((sup_eq_left.mp e.symm) (in_ray _))))
  rw [show finrank ℂ (ray z.val) = 1 from finrank_span_singleton a] at dim
  exact ⟨⟨u,l hu⟩,a,nu,(Submodule.eq_of_le_of_finrank_le k (p.le.trans dim)).symm⟩

variable (p : Along (r := r) D z w)

include p

theorem Along.ends : z.val ∈ D ∧ w.val ∈ D := by
  rw [p.eq]
  exact ⟨Submodule.mem_sup_left (in_ray _),Submodule.mem_sup_right (in_ray _)⟩

theorem Along.dim : finrank ℂ D = 2 := by
  have d := Submodule.finrank_lt_finrank_of_lt (show ray z.val < ray z.val ⊔ ray w.val from
    lt_of_le_of_ne le_sup_left (fun e => p.nw ((sup_eq_left.mp e.symm) (in_ray _))))
  rw [show finrank ℂ (ray z.val) = 1 from finrank_span_singleton p.nz] at d
  rw [p.eq]
  exact le_antisymm (dim_plane _ _) d

theorem Along.points (t : ℂ) : Along (r := r) D (z+t • w) w := by
  have nz : z.val + t • w.val ≠ 0 := by
    intro e
    have eq := eq_neg_of_add_eq_zero_right e
    by_cases a : t = 0
    · rw [a,zero_smul,add_zero] at e
      exact p.nz e
    exact p.nw (((ray z.val).smul_mem_iff a).mp (eq.symm ▸ (ray z.val).neg_mem (in_ray _)))
  have l : D ≤ ray (z.val+t • w.val) ⊔ ray w.val := by
    rw [p.eq]
    apply sup_le _ le_sup_right
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    have h := (ray (z.val+t • w.val) ⊔ ray w.val : Submodule ℂ V).sub_mem
      (Submodule.mem_sup_left (in_ray _)) (Submodule.mem_sup_right ((ray w.val).smul_mem t (in_ray _)))
    rwa [add_sub_cancel_right] at h
  refine ⟨nz,?_,Submodule.eq_of_le_of_finrank_le l ((dim_plane _ _).trans p.dim.ge)⟩
  intro k
  have e : ray w.val ≤ ray (z.val+t • w.val) := (Submodule.span_singleton_le_iff_mem _ _).mpr k
  rw [sup_eq_left.mpr e] at l
  have c := (Submodule.finrank_mono l).trans (dim_ray _)
  rw [p.dim] at c
  contradiction

theorem Along.general (H : Submodule ℂ V) :
    ∀ᶠ t : ℂ in cofinite, (z+t • w).val ∈ H → D ≤ H := by
  by_cases e : ∃ t : ℂ, z.val+t • w.val ∈ H
  · obtain ⟨u,hu⟩ := e
    filter_upwards [eventually_cofinite_ne u] with t ht
    intro h
    have v : z.val+t • w.val ∈ H := h
    have k := H.sub_mem v hu
    rw [add_sub_add_left_eq_sub,← sub_smul] at k
    have m := (H.smul_mem_iff (sub_ne_zero.mpr ht)).mp k
    rw [(p.points t).eq]
    exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr h)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
  exact Eventually.of_forall fun t h => (e ⟨t,h⟩).elim

theorem Along.fibers (s : Finset (Fin 40)) :
    ∀ᶠ t : ℂ in cofinite, ∀ x ∈ D, finrank ℂ (fiber (freeInputs r.F s) (z+t • w).val) ≤
      finrank ℂ (fiber (freeInputs r.F s) x) := by
  let A := reads r.F s
  let R (x : V) : Fin 5 := ⟨rk (A x),Nat.lt_succ_of_le ((A x).finrank_range_le.trans dimV.le)⟩
  obtain ⟨_,⟨x,hx,rfl⟩,m⟩ := Set.Finite.exists_maximal (Set.toFinite (R '' (D : Set V)))
    ⟨_,0,D.zero_mem,rfl⟩
  have high (y) (hy : y ∈ D) : rk (A y) ≤ rk (A x) :=
    le_of_not_gt fun h => (not_le.mpr h) (m ⟨_,hy,rfl⟩ h.le)
  have a : ∃ b c : ℂ, x = b • z.val + c • w.val := by
    rw [p.eq] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨b,c,rfl⟩
  obtain ⟨b,c,e⟩ := a
  filter_upwards [eventual_rank (A z.val) (A w.val) b c] with t h
  intro y hy
  have k := high y hy
  rw [e,map_add,map_smul,map_smul] at k
  have j : rk (reads r.F s y) ≤ rk (reads r.F s (z+t • w).val) := by
    change rk (A y) ≤ rk (A (z.val+t • w.val))
    rw [map_add,map_smul]
    exact k.trans h
  have u := reads_dim r.F s y
  have v := reads_dim r.F s (z+t • w).val
  omega

end Rank41.Cub

#print axioms Rank41.Cub.Along.fibers
#print axioms Rank41.Cub.eventually_injective
