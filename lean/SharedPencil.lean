import FiveTests

/-! # The common rectangle determines one line of row pairs -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


theorem large_carried {z : V} {p q : V × V} (nz : z ≠ 0) (see : Sees r.F z)
    (hp : p ∈ r.rowPairAt z) (hq : q ∈ r.rowPairAt z) (np : p ≠ 0)
    (d : 4 ≤ finrank ℂ (r.carriedTo z p.1 ⊓ r.carriedTo z q.1 : Submodule ℂ Mat4)) :
    ∃ c : ℂ, q = c • p := by
  let S := r.carriedTo z p.1 ⊓ r.carriedTo z q.1
  let D := LinearMap.range ((send r.F r.X).comp (rowOuter z))
  have k : finrank ℂ D ≤ 4 := ((send r.F r.X).comp (rowOuter z)).finrank_range_le.trans dimV.le
  let A := ((pack r.F (vecMulVec z p.1)).domRestrict S).codRestrict D (fun x => x.property.1)
  let B := ((pack r.F (vecMulVec z q.1)).domRestrict S).codRestrict D (fun x => x.property.2)
  have kill (x : S) (nx : x ≠ 0) (v : V × V) (hv : v ∈ r.rowPairAt z)
      (zero : send r.F x.val (vecMulVec z v.1) = 0) : v = 0 := by
    by_contra ne
    have h := Submodule.finrank_eq_zero.mp (see v.1 (r.first_component nz hv ne))
    exact nx (Subtype.ext (LinearMap.ker_eq_bot.mp h (show
      pack r.F (vecMulVec z v.1) x.val = pack r.F (vecMulVec z v.1) 0 from zero.trans (map_zero _).symm)))
  rcases singular_member A B (lt_of_lt_of_le (by decide : 0 < 4) d) (k.trans d) with
    ⟨x,nx,e⟩|⟨c,x,nx,e⟩
  · exact (np (kill x nx p hp (congrArg Subtype.val e))).elim
  refine ⟨c,sub_eq_zero.mp (kill x nx _ ((r.rowPairAt z).sub_mem hq ((r.rowPairAt z).smul_mem c hp)) ?_)⟩
  change send r.F x.val (vecMulVec z (q.1 - c • p.1)) = 0
  rw [vecMulVec_sub,vecMulVec_smul,map_sub,map_smul,sub_eq_zero]
  exact congrArg Subtype.val e

theorem four_large {s u : Radial n} (a : s.x = r.y) (b : s.y = r.x) (c : u.x = r.x)
    (h : s.q u.y ≠ 0) {w : V} (hw : r.scoreN w = 1)
    (D : Submodule ℂ Mat4) (x : s.X ∈ D) (p : s.P ∈ D)
    (i : r.onTangent r.p 0 ∈ D) (l : u.onTangent u.p 0 ∈ D) : 4 ≤ finrank ℂ D := by
  let R := Submodule.span ℂ {r.onTangent (r.move w) w}
  have t := r.five_large a b c h hw (D ⊔ R) (Submodule.mem_sup_left x)
    (Submodule.mem_sup_left p) (Submodule.mem_sup_left i)
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))) (Submodule.mem_sup_left l)
  have j := Submodule.finrank_sup_add_finrank_inf_eq D R
  have k : finrank ℂ R ≤ 1 := by
    by_cases ne : r.onTangent (r.move w) w = 0
    · unfold R; rw [ne,Submodule.span_zero_singleton,finrank_bot]; decide
    exact (finrank_span_singleton ne).le
  omega

end Rank41.Radial

#print axioms Rank41.Radial.large_carried
#print axioms Rank41.Radial.four_large
