import ExtraTandem

/-! # A single chosen tangent works for every pair of proportional rows -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

namespace Double
variable (q : Double s b B)
include q


theorem scalar {A : r.pairSpace} (h : r.slice b A = 0) : ∃ a : ℂ, A = a • B := by
  have e : Extn.line B = r.onPlane b :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr q.m)
      (q.pt.dim.le.trans (finrank_span_singleton q.nb).ge)
  obtain ⟨a,v⟩ := Submodule.mem_span_singleton.mp
    (e.ge (show A ∈ r.onPlane b from h))
  exact ⟨a,v.symm⟩

theorem pair_differential (k : s.Moves b) {i j : Fin 40}
    {t : ℂ} (w : word r B i = t * word r B j)
    (u : s.seenAt i b B = t • s.seenAt j b B) {c : V} {C : r.pairSpace}
    (travel : r.slice b C + r.slice c B = 0) :
    ∃ a : ℂ, word r C i = t * word r C j + a * word r B j ∧
      s.seenAt i b C + s.seenAt i c B =
        t • (s.seenAt j b C + s.seenAt j c B) + a • s.seenAt j b B := by
  obtain ⟨A,D,h,v,y,z⟩ := k.pair q.m w u c
  obtain ⟨a,ea⟩ := q.scalar (A := A - C) (by rw [map_sub,sub_eq_zero]; exact add_right_cancel (v.trans travel.symm))
  obtain ⟨d,ed⟩ := q.scalar (A := D - t • C) (by
    rw [map_sub,map_smul,sub_eq_zero]
    apply add_right_cancel (b := t • r.slice c B)
    rw [y,← smul_add,travel,smul_zero])
  rw [sub_eq_iff_eq_add.mp ea,sub_eq_iff_eq_add.mp ed,map_add,map_add,map_smul,map_smul,
    map_smul,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,w] at h
  refine ⟨d-a*t,by linear_combination h,?_⟩
  rw [sub_eq_iff_eq_add.mp ea,sub_eq_iff_eq_add.mp ed,map_add,map_add,map_smul,map_smul,
    map_smul,u] at z
  rw [smul_add,sub_smul,← smul_smul]
  rw [add_assoc] at z
  rw [eq_sub_of_add_eq' z]
  abel

end Double

end Rank41.Extra

#print axioms Rank41.Extra.Double.pair_differential
