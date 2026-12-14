import ExtraSpecial

/-! # Lifting a product with a centered first input -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s)

theorem centered (t : Trial r s) (m : B ∈ r.onPlane b) (x : T) (w z : V) :
    s.Z B (read r (p.center (r.surface w z)) * read r (r.panel b x)) =
      s.effects.mkQ (vecMulVec z (vecMul w (s.H b B x))) := by
  rw [center_at,map_sub,map_smul,sub_mul,smul_mul_assoc,map_sub,map_smul,
    s.field t.g.cov m,s.product_value t.g.cov m _ (fun _ h => h),X,vecMulVec_mul,
    (s.H_row t.g.cov t.ready m x).1,vecMulVec_zero,map_zero,smul_zero,sub_zero]

theorem center_respects (g : r.Covered) (w z : V) :
    Respects r.F r.X (p.center (r.surface w z)) := by
  intro i h
  rw [center_at,map_sub,map_smul,r.surface_off g _ _ i h,h,smul_zero,sub_zero]

theorem lifted (t : Trial r s) (e : Eligible (entries r.A) (entries r.N))
    (m : B ∈ r.onPlane b) (f : FreeRow r.y b) (x : T) (w z : V)
    (q : p.c ⬝ᵥ z = 0 ∨ vecMul p.c (r.panel b x) = 0) :
    s.restrictedSyn B (coordinateMap s.restᶜ
      (read r (p.center (r.surface w z)) * read r (r.panel b x))) =
      vecMulVec z (vecMul w (s.H b B x)) := by
  rw [s.restricted_eq (s.product_off (q.imp (p.relative t e _ _)
      (p.controls t e (panel_cut x).1 (panel_cut x).2))),
    s.exact_product t.g.cov m (p.center_respects t.g.cov w z) x
      (q.symm.imp (p.vanishing t e m f) (p.relative t e _ _)),
    center_at,Matrix.sub_mul,Matrix.smul_mul,X,vecMulVec_mul,
    (s.H_row t.g.cov t.ready m x).1,vecMulVec_zero,smul_zero,sub_zero,
    r.surface_mul _ _ _ (s.H_row t.g.cov t.ready m x).1]

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.lifted
#print axioms Rank41.Extra.Face.centered
