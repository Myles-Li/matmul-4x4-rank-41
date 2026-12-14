import QuintPhysical

/-! # At most four pairs have both sets of rows on the common plane -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


namespace Case
variable (a : Case r s)
include a

theorem proper : LinearMap.range (firstInput r) < r.pairSpace := by
  have l : LinearMap.range (firstInput r) ≤ r.pairSpace := by
    rintro _ ⟨x,rfl⟩
    exact (r.pair_mem _).mpr ⟨_,coupled x⟩
  apply lt_of_le_not_ge l
  intro k
  let proj : r.E →ₗ[ℂ] V := (LinearMap.fst ℂ V V).domRestrict r.E
  have h : actualRows r ≤ r.W.comap proj := by
    apply iSup_le
    intro v
    rintro _ ⟨B,rfl⟩
    change vecMul v B.val ∈ r.W
    obtain ⟨x,m⟩ := k B.property
    rw [← m]
    exact x.val.1.property v
  obtain ⟨u,v,m,n⟩ := a.extra
  exact n (h (a.actual.ge (Submodule.mem_top (x := (⟨(u,v),m⟩ : r.E)))))

theorem twelve : 12 ≤ finrank ℂ (LinearMap.range (physical r)) := by
  have k := Submodule.finrank_lt_finrank_of_lt a.proper
  rw [LinearMap.finrank_range_of_inj (first_injective r),a.pairs,a.five] at k
  have h := (physical r).finrank_range_add_finrank_ker
  rw [finrank_prod,block_size,a.counts.1] at h
  change finrank ℂ (LinearMap.range (physical r)) + finrank ℂ (Couples r) = 16 at h
  omega

theorem silence {C : Mat4} (l : C ∈ envelope r) {B : Mat4} (b : B ∈ Block r) (M : Mat4) :
    pairing C (M * B) = 0 := by
  rw [← Twv.product_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [pairing_outer,a.vanishes l (b _),dotProduct_zero]

theorem perpendicular {C : Mat4} (m : C ∈ r.firstPanel) (x : Domain r)
    {B : Mat4} (b : B ∈ Block r) : weighted r C x ⬝ᵥ rightData r B = 0 := by
  change weighted r C x ⬝ᵥ (fun i => r.F.right i B) = 0
  rw [product a.front.cov x m B,a.silence (Submodule.mem_sup_left m) b,
    a.silence (Submodule.mem_sup_right
      (show r.nextTest C ∈ r.firstPanel.map r.nextTest from ⟨C,m,rfl⟩)) b,sub_zero]

end Case

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.twelve
#print axioms Rank41.Radial.Quint.Case.perpendicular
