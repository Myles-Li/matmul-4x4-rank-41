import TwoSides

/-! # Commuting the motions at two independent flags -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil

open Filter Topology
open scoped Matrix.Norms.Elementwise


def carriedTo (z v : V) :=
  (LinearMap.range ((send r.F r.X).comp (rowOuter z))).comap (pack r.F (vecMulVec z v))

theorem carried_mem {z v w : V} {M : Mat4}
    (h : r.LiftsTo (vecMulVec z v) M (vecMulVec z w)) : M ∈ r.carriedTo z v := ⟨w,h⟩

theorem carried_bound {z v : V} (see : Sees r.F z) (nv : v ≠ 0) :
    finrank ℂ (r.carriedTo z v) ≤ 4 := by
  let P := pack r.F (vecMulVec z v)
  let D := LinearMap.range ((send r.F r.X).comp (rowOuter z))
  have inj : Function.Injective P := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (see v nv))
  let A := (P.domRestrict (r.carriedTo z v)).codRestrict D (fun x => x.property)
  have m : Function.Injective A := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
  exact (LinearMap.finrank_le_finrank_of_injective m).trans
    (((send r.F r.X).comp (rowOuter z)).finrank_range_le.trans dimV.le)

variable {r s u : Radial n} {C D E : Mat4} {w z x b d v : V} {t : ℂ}

theorem commute_on (l : r.Side s C w) (k : u.Side s C z) (ind : u.y ∉ ray r.y)
    (e : s.LiftsTo C (r.onTangent b d) D) (f : s.LiftsTo C (u.onTangent x v) E)
    (i : Respects s.F s.X (r.onTangent b d)) (j : Respects s.F s.X (u.onTangent x v))
    (m : r.onTangent b d * C = 0) (o : u.onTangent x v * C = 0) :
    vecMul x D = 0 := by
  have a := s.silent_lift e m
  have c := s.silent_lift f o
  rw [k.same] at a
  rw [l.same] at c
  have rel := s.commute_lifts e f i j
  rw [onTangent,onTangent,Matrix.add_mul,Matrix.add_mul,vecMulVec_mul,vecMulVec_mul,
    vecMulVec_mul,vecMulVec_mul,a,c,vecMulVec_zero,vecMulVec_zero,add_zero,add_zero] at rel
  by_contra bad
  exact ind (column_ray rel bad)

theorem Side.reduce (l : r.Side s C w) (k : u.Side s C z) (ind : u.y ∉ ray r.y)
    (a : u.score z = -t) (c : u.scoreN z = 1)
    (e : s.LiftsTo C (r.onTangent b d) D) (i : Respects s.F s.X (r.onTangent b d))
    (m : r.onTangent b d * C = 0) :
    ∃ v, D = vecMulVec (u.axis t) v := by
  obtain ⟨P,p⟩ := k.left
  obtain ⟨M,q⟩ := k.right
  have h := s.silent_lift e m
  rw [k.same] at h
  exact ⟨_,u.as_axis a c h (commute_on l k ind e p i k.radial m k.killP)
    (commute_on l k ind e q i k.mixed m k.killW)⟩

theorem Side.both {y v₀ : V} (l : r.Side s (vecMulVec y v₀) w)
    (k : u.Side s (vecMulVec y v₀) z) (ind : u.y ∉ ray r.y)
    (a : u.score z = -t) (c : u.scoreN z = 1) (h : u.axis t ∈ ray y) :
    r.onTangent r.p 0 ∈ s.carriedTo y v₀ ∧
    r.onTangent (r.move w) w ∈ s.carriedTo y v₀ := by
  obtain ⟨m,mh⟩ := Submodule.mem_span_singleton.mp h
  obtain ⟨P,p⟩ := l.left
  obtain ⟨M,q⟩ := l.right
  obtain ⟨x,hx⟩ := l.reduce k ind a c p l.radial l.killP
  obtain ⟨d,hd⟩ := l.reduce k ind a c q l.mixed l.killW
  rw [← mh,smul_vecMulVec,← vecMulVec_smul] at hx hd
  rw [hx] at p
  rw [hd] at q
  exact ⟨s.carried_mem p,s.carried_mem q⟩

end Rank41.Radial

#print axioms Rank41.Radial.Side.both
#print axioms Rank41.Radial.carried_bound
