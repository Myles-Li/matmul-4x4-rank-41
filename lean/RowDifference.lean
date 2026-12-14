import PairGrid
import TightView
import MatrixSupports

/-! # The defect of a scalar row relation -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


def diff (c : ℂ) := ((LinearMap.snd ℂ V V) - c • LinearMap.fst ℂ V V).domRestrict r.E
abbrev delta (c : ℂ) := LinearMap.range (r.diff c)
def diagonal (c : ℂ) := r.E.comap ((LinearMap.id : V →ₗ[ℂ] V).prod (c • LinearMap.id))

theorem mem_diagonal (c : ℂ) (u : V) :
    u ∈ r.diagonal c ↔ (u,c • u) ∈ r.E := Iff.rfl

theorem in_delta (c : ℂ) {u v : V} (e : (u,v) ∈ r.E) :
    v - c • u ∈ r.delta c := ⟨⟨_,e⟩,rfl⟩

theorem W_le_delta (c : ℂ) : r.W ≤ r.delta c := by
  intro u hu
  simpa only [smul_zero,sub_zero] using r.in_delta c (r.mem_W.mp hu)

theorem dim_diagonal (c : ℂ) :
    finrank ℂ (r.delta c) + finrank ℂ (r.diagonal c) = finrank ℂ r.E := by
  let L := (LinearMap.fst ℂ V V).domRestrict r.E
  let K := LinearMap.ker (r.diff c)
  have f (w : K) : w.val.val.2 = c • w.val.val.1 :=
    sub_eq_zero.mp (show w.val.val.2 - c • w.val.val.1 = 0 from w.property)
  have eq : LinearMap.range (L.domRestrict K) = r.diagonal c := by
    ext u
    constructor
    · rintro ⟨w,rfl⟩
      change (w.val.val.1,c • w.val.val.1) ∈ r.E
      rw [← f w]
      exact w.val.property
    · intro h
      exact ⟨⟨⟨(u,c • u),h⟩,sub_self _⟩,rfl⟩
  have inj : Function.Injective (L.domRestrict K) := by
    intro u v h
    have a : u.val.val.1 = v.val.val.1 := h
    exact Subtype.ext (Subtype.ext (Prod.ext a (by rw [f,f,a])))
  rw [← eq,LinearMap.finrank_range_of_inj inj]
  exact (r.diff c).finrank_range_add_finrank_ker

theorem dim_delta (c : ℂ) :
    finrank ℂ r.pairSpace ≤ 3 * finrank ℂ (r.delta c) := by
  let T := r.mate - c • r.pairSpace.subtype
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro B h
    have eq : r.mate B = c • B.val := sub_eq_zero.mp h
    by_contra bad
    have nb : B.val ≠ 0 := fun t => bad (Subtype.ext t)
    apply no_scalar r.correct r.g.detects r.pure.independent _ nb c
    rw [← r.mate_eq B,eq,map_smul]
  have sub : LinearMap.range T ≤ rowsIn (r.delta c) ⊓ r.U := by
    rintro _ ⟨B,rfl⟩
    change r.mate B - c • B.val ∈ _
    constructor
    · intro z
      rw [vecMul_sub,vecMul_smul]
      exact r.in_delta _ (r.paired_rows (r.mate_eq B) _)
    · have h := r.pair_rows (r.mate_eq B)
      exact r.U.sub_mem h.2 (r.U.smul_mem _ h.1)
  have a := (Submodule.finrank_mono sub).trans (row_capacity _ r.g.toFrame.right_ne)
  rwa [LinearMap.finrank_range_of_inj inj] at a

end Rank41.Radial

#print axioms Rank41.Radial.dim_delta
#print axioms Rank41.Radial.dim_diagonal
