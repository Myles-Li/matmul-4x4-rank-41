import CubGeneral

/-! # The physical kernel cannot contain the whole fixed plane pencil -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

open Extn Filter

variable {r : Radial 40} {D : Submodule ℂ V} {z w : perp r.y}

theorem Along.fixed_some (p : Along (r := r) D z w) (g : r.Rich) (P : r.Projection) :
    ∃ t : ℂ, Function.Injective (fixed P D z + t • fixed P D w) := by
  by_contra! bad
  let Z (t : ℂ) := z + t • w
  have k : Runs Z 1 w := .succ _ (.const _)
  let L := fixed P D
  have fail (t : ℂ) : ¬ Function.Injective (L (Z t)) := by
    rw [show Z t = _ from rfl,map_add,map_smul]
    exact bad t
  obtain ⟨x,n,v,h,nv,nx,f⟩ := primitive (X := ↥r.E) (Y := r.cokernel × (ann D →ₗ[ℂ] End ℂ V)) (A := fun t => L (Z t))
    (fun u => by
      have j (t : ℂ) : L (Z t) u = L z u + t • L w u := by
        dsimp only [Z]
        rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
      simp only [j]
      exact Curve.line (L z u) (L w u)) (Eventually.of_forall fail)
  have b := (k.bilinear (Y := ↥r.E) (Z := r.cokernel × (ann D →ₗ[ℂ] End ℂ V)) L h).vanishing (Eventually.of_forall f)
  obtain ⟨d,e,q⟩ := tests p.nz p.nw
  let β (t : ℂ) := e + t • (-d)
  have u : Runs β 1 (-d) := .succ _ (.const _)
  have r0 := (k.bilinear (Y := ↥r.E) (Z := V →ₗ[ℂ] End ℂ V) (family P) h).bilinear
    (LinearMap.id : (V →ₗ[ℂ] End ℂ V) →ₗ[ℂ] (V →ₗ[ℂ] End ℂ V)) u
  change Runs (fun t => family P (Z t) (x t) (β t)) (1+n+1) (family P w v (-d)) at r0
  apply no_invertible_curve r0 (by omega)
  · have nw : w ≠ 0 := fun t => p.nw ((show w.val = 0 from congrArg Subtype.val t).symm ▸
      Submodule.zero_mem _)
    exact fixed_inj g P nw nv b (by rw [neg_dotProduct,q.nd,neg_zero])
      (w := z) (by rw [neg_dotProduct,q.ad]; exact neg_ne_zero.mpr one_ne_zero)
      (by rw [p.eq,sup_comm])
  intro t
  apply fixed_inj g P (fun a => (p.points t).nz (congrArg Subtype.val a)) (nx t) (f t)
    (w := w)
  · change (e+t • (-d)) ⬝ᵥ (z.val+t • w.val) = 0
    rw [add_dotProduct,smul_dotProduct,neg_dotProduct,dotProduct_add,dotProduct_add,
      dotProduct_smul,dotProduct_smul,q.ad,q.ae,q.nd,q.ne,smul_zero,zero_add,add_zero,
      smul_neg,add_neg_cancel]
  · change (e+t • (-d)) ⬝ᵥ w.val ≠ 0
    rw [add_dotProduct,smul_dotProduct,neg_dotProduct,q.nd,q.ne,neg_zero,smul_zero,add_zero]
    exact one_ne_zero
  exact (p.points t).eq.le

theorem Along.fixed_general (p : Along (r := r) D z w) (g : r.Rich) (P : r.Projection) :
    ∀ᶠ t : ℂ in cofinite, Function.Injective (fixed P D (z+t • w)) := by
  filter_upwards [eventually_injective (X := ↥r.E) (Y := r.cokernel × (ann D →ₗ[ℂ] End ℂ V)) (fixed P D z) (fixed P D w) (p.fixed_some g P)] with t h
  rwa [map_add,map_smul]

theorem fixed_nonzero (c : r.Covered) (P : r.Projection)
    (inj : Function.Injective (fixed P D z)) (hz : z.val ∈ D)
    {x : r.E} (nx : x ≠ 0) (cut : r.cut z x = 0) :
    ∃ b ∈ ann D, ∃ a : V,
      send r.F (r.surface b a) (vecMulVec z.val x.val.1) ∉ r.realWords := by
  by_contra! bad
  apply nx
  apply inj
  rw [map_zero]
  apply Prod.ext cut
  apply LinearMap.ext
  intro b
  apply LinearMap.ext
  intro a
  exact (P.slice_zero c (r.cut_zero cut) (ann_iff.mp b.property _ hz) a).mpr (bad _ b.property a)

end Rank41.Cub

#print axioms Rank41.Cub.Along.fixed_general
#print axioms Rank41.Cub.fixed_nonzero
