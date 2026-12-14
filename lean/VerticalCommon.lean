import VerticalRelation

/-! # A common nine-dimensional subspace when a pure row is nonzero -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

def silent := v.input ⊓ LinearMap.ker (Seven.decodeAt r v.s) ⊓
  LinearMap.ker (Seven.decodeAt r v.w)

theorem detected {s : Datum 40} (h : rowTerm v.z s ∈ t.pool)
    {M : Mat4} (k : M ∈ v.input) {i : Fin 40} (a : i ∉ r.I)
    (n : r.F.right i (vecMulVec v.z (Seven.decodeAt r s M)) ≠ 0) :
    r.F.left i M ≠ 0 := by
  obtain ⟨w,p⟩ := ((t.pool_iff _).mp h).1.2.2
  have t := congrFun (v.at_pure p k) i
  change r.F.left i M * w i = ev _ _ _ _ i at t
  rw [ev,if_neg (fun e => a (r.ij_subset (by simpa using e)))] at t
  exact left_ne_zero_of_mul (t.symm ▸ n)

theorem either_blind {s w : Datum 40} (p : rowTerm v.z s ∈ t.pool)
    (q : rowTerm v.z w ∈ t.pool) {M : Mat4} (k : M ∈ v.input)
    (n : Seven.decodeAt r s M ≠ 0) :
    Blind r v.z (v.input ⊓ LinearMap.ker (Seven.decodeAt r s) ⊓
      LinearMap.ker (Seven.decodeAt r w)) (ray (Seven.decodeAt r s M)) ∧
    Seven.decodeAt r w M ∈ ray (Seven.decodeAt r s M) := by
  obtain ⟨j,a⟩ := ((t.pool_iff _).mp p).1.2.2
  obtain ⟨l,b⟩ := ((t.pool_iff _).mp q).1.2.2
  obtain ⟨i,d,e⟩ := v.detector n
  have c := v.detected p k d e
  have u := Blind.first v.input_dim.ge (v.reads a)
  obtain ⟨z,g⟩ := Blind.shared_line v.input_dim.ge (v.reads a) (v.reads b) v.nz k n c e
  have y : v.input.map (Seven.decodeAt r s) = ray (Seven.decodeAt r s M) :=
    Submodule.eq_of_le_of_finrank_le
      (Seven.line_comparison (u.line v.nz) ⟨M,k,rfl⟩ n (in_ray _))
      (by rw [ray,finrank_span_singleton n]
          exact positive_sub (by
            intro h
            have t : Seven.decodeAt r s M ∈ v.input.map (Seven.decodeAt r s) := ⟨M,k,rfl⟩
            rw [h,Submodule.mem_bot] at t
            exact n t))
  rw [inf_eq_left.mpr z,← y]
  exact ⟨u,g ⟨M,k,rfl⟩⟩

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.either_blind
