import VerticalFaithful

/-! # Symmetry of the corrections in the pure and mixed identities -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

theorem pure_corr {s : Datum 40} (g : rowTerm v.z s ∈ t.pool) (M : Mat4) (a : V) :
    s.2 a M = s.2 a (vecMulVec (M *ᵥ v.z) r.y) := by
  have h (x b : V) : s.2 a (vecMulVec x b) = s.2 a (vecMulVec (vecMulVec x b *ᵥ v.z) r.y) := by
    have e := ((t.pool_iff _).mp g).1.switch r.y b
    rw [rowTerm_eq,rowTerm_eq,v.norm,one_smul,map_smul] at e
    rw [outer_apply,smul_vecMulVec,map_smul]
    exact LinearMap.congr_fun (LinearMap.congr_fun e x) a
  rw [← Matrix.mul_one M,← product_sum,map_sum,Matrix.sum_mulVec]
  change _ = s.2 a (colOuter r.y _)
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun _ _ => h _ _

theorem base_corr {u : r.pairSpace} (g : u ∈ v.space) (M : Mat4) (a : V) :
    (t.base u).2 a M = v.s.2 a (vecMulVec (M *ᵥ rowColumn t d.f u) r.y) +
      v.w.2 a (vecMulVec (M *ᵥ rowColumn t d.j u) r.y) := by
  have h (x b : V) : (t.base u).2 a (vecMulVec x b) =
      v.s.2 a (vecMulVec (vecMulVec x b *ᵥ rowColumn t d.f u) r.y) +
      v.w.2 a (vecMulVec (vecMulVec x b *ᵥ rowColumn t d.j u) r.y) := by
    have e := ((t.pool_iff _).mp (show v.mixed u ∈ t.pool from g)).1.switch r.y b
    rw [v.mixed_at_y,v.mixed_at,map_add,map_add,map_smul,map_smul,map_smul,
      pulse_base t u r.y,t.read_y,map_zero,smul_zero,zero_add] at e
    rw [outer_apply,outer_apply,smul_vecMulVec,smul_vecMulVec,map_smul,map_smul]
    exact LinearMap.congr_fun (LinearMap.congr_fun e x) a
  rw [← Matrix.mul_one M,← product_sum,map_sum,Matrix.sum_mulVec,Matrix.sum_mulVec]
  change _ = v.s.2 a (colOuter r.y _) + v.w.2 a (colOuter r.y _)
  rw [map_sum,map_sum,map_sum,map_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => h _ _

theorem mixed_corr {u : r.pairSpace} (g : u ∈ v.space) (M : Mat4) :
    (t.base u).2 (M *ᵥ v.z) M =
      v.s.2 (M *ᵥ rowColumn t d.f u) M + v.w.2 (M *ᵥ rowColumn t d.j u) M := by
  rw [v.base_corr g,v.pure_corr v.ps M,v.pure_corr v.pw M,
    ((t.slice_iff _).mp v.sx).1.2.1,((t.slice_iff _).mp v.wx).1.2.1]

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.mixed_corr
