import ExtnTarget
import ProjectedSlices
import ChartForty

/-! # Polynomial pencils and the simultaneous row constraints -/

noncomputable section
namespace Rank41.Cub
open Module Matrix Rank41.Incidence
open CoefficientRankSum RectangularCompletion Restriction Pencil
open scoped Classical

open Extn Filter

theorem no_invertible_curve {A : ℂ → End ℂ V} {d : ℕ} {B : End ℂ V}
    (p : Runs A d B) (nd : d ≠ 0) (nj : Function.Injective B)
    (f : ∀ t, Function.Injective (A t)) : False := by
  obtain ⟨z,nz⟩ := exists_ne (0 : V)
  let D := ray z
  let L (t) := D.mkQ.comp (A t)
  have pL (x : V) : Curve (fun t => L t x) := (p.curve.map (LinearMap.applyₗ x)).map D.mkQ
  have fail : ∀ᶠ t in cofinite, ¬ Function.Injective (L t) := by
    apply Eventually.of_forall
    intro t inj
    have m := LinearMap.finrank_le_finrank_of_injective inj
    have u := D.finrank_quotient_add_finrank
    rw [show finrank ℂ D = 1 from finrank_span_singleton nz] at u
    omega
  obtain ⟨x,e,w,k,nw,nx,h⟩ := primitive pL fail
  have a := p.bilinear (LinearMap.id : End ℂ V →ₗ[ℂ] End ℂ V) k
  change Runs (fun t => A t (x t)) (d + e) (B w) at a
  have t := independent_line a (fun u => nw (nj (u.trans (map_zero _).symm)))
    (fun t e => nx t (f t (e.trans (map_zero _).symm)))
    (z := z) (Eventually.of_forall fun t => (Submodule.Quotient.mk_eq_zero D).mp (h t))
  omega

variable {r : Radial 40} {z w : perp r.y} {D : Submodule ℂ V}

def array (r : Radial 40) : perp r.y →ₗ[ℂ] r.E →ₗ[ℂ] r.cokernel where
  toFun := r.cut
  map_add' a b := by
    apply LinearMap.ext
    intro x
    have t := r.cut_sub b a (-1) x
    rw [show a - (-1:ℂ) • b = a+b by apply Subtype.ext; simp,
      neg_one_smul,sub_neg_eq_add] at t
    exact t
  map_smul' t a := by
    apply LinearMap.ext
    intro x
    have u : r.cut 0 x = 0 := by simpa using r.cut_sub a a 1 x
    have v := r.cut_sub a 0 (-t) x
    rw [u,show 0 - (-t) • a = t • a by apply Subtype.ext; simp,
      neg_smul,sub_neg_eq_add,zero_add] at v
    exact v

def family (P : r.Projection) : perp r.y →ₗ[ℂ] r.E →ₗ[ℂ] V →ₗ[ℂ] End ℂ V :=
  (LinearMap.lcomp ℂ (V →ₗ[ℂ] End ℂ V) r.toFirst).comp P.slices

def fixed (P : r.Projection) (D : Submodule ℂ V) :
    perp r.y →ₗ[ℂ] r.E →ₗ[ℂ] r.cokernel × (ann D →ₗ[ℂ] End ℂ V) where
  toFun z := (r.cut z).prod ((LinearMap.lcomp ℂ (End ℂ V) (ann D).subtype).comp (family P z))
  map_add' z w := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (LinearMap.congr_fun ((array r).map_add z w) x)
      (LinearMap.ext (fun b => LinearMap.congr_fun
        (LinearMap.congr_fun ((family P).map_add z w) x) b.val))
  map_smul' t z := by
    apply LinearMap.ext
    intro x
    exact Prod.ext (LinearMap.congr_fun ((array r).map_smul t z) x)
      (LinearMap.ext (fun b => LinearMap.congr_fun
        (LinearMap.congr_fun ((family P).map_smul t z) x) b.val))

theorem fixed_inj (g : r.Rich) (P : r.Projection) (nz : z ≠ 0)
    {x : r.E} (nx : x ≠ 0) (a : fixed P D z x = 0)
    {b : V} (bz : b ⬝ᵥ z.val = 0) (bw : b ⬝ᵥ w.val ≠ 0)
    (l : D ≤ ray z.val ⊔ ray w.val) :
    Function.Injective (family P z x b) := by
  have c : r.cut z x = 0 := congrArg Prod.fst a
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr
  apply LinearMap.range_eq_top.mp
  apply P.slice_full g.reg (by decide) g.strong.cov nz (r.first_ne nz nx c) (r.cut_zero c)
  intro u uz d
  let t := (u ⬝ᵥ w.val) / (b ⬝ᵥ w.val)
  have v : u - t • b ∈ ann D := by
    apply ann_iff.mpr
    have k : D ≤ perp (u-t • b) := by
      apply l.trans
      apply sup_le <;> apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      · change (u-t • b) ⬝ᵥ z.val = 0
        rw [sub_dotProduct,smul_dotProduct,uz,bz,smul_zero,sub_zero]
      change (u-t • b) ⬝ᵥ w.val = 0
      unfold t
      rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,div_mul_cancel₀ _ bw,sub_self]
    exact fun _ h => k h
  have m : family P z x (u-t • b) = 0 :=
    LinearMap.congr_fun (congrArg Prod.snd a) (⟨_,v⟩ : ann D)
  rw [map_sub,map_smul,sub_eq_zero] at m
  refine ⟨t • d,?_⟩
  change family P z x b (t • d) = family P z x u d
  rw [m,map_smul,LinearMap.smul_apply]

end Rank41.Cub

#print axioms Rank41.Cub.no_invertible_curve
#print axioms Rank41.Cub.fixed_inj
