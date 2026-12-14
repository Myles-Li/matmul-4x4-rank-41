import ExtnDescription

/-! # Projected kernel dimensions along a rotating pencil -/

noncomputable section
namespace Rank41.Extn
open Module Matrix Rank41.Incidence

open Radial Motion Pencil Filter Topology
variable {n : ℕ} {r : Radial n} {b : V}


section
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

theorem projected_rank (A : X →ₗ[ℂ] Y) (L : X →ₗ[ℂ] Z) :
    rk (A.prod L) = rk A + finrank ℂ ((LinearMap.ker A).map L) := by
  let D := L.domRestrict (LinearMap.ker A)
  have eq : (LinearMap.ker D).map (LinearMap.ker A).subtype = LinearMap.ker (A.prod L) := by
    ext x
    constructor
    · rintro ⟨u,k,rfl⟩
      exact LinearMap.mem_ker.mpr (Prod.ext (show A u.val = 0 from u.property)
        (show L u.val = 0 from k))
    intro e
    have h := LinearMap.mem_ker.mp e
    exact ⟨⟨x,LinearMap.mem_ker.mpr (congrArg Prod.fst h)⟩,
      LinearMap.mem_ker.mpr (congrArg Prod.snd h),rfl⟩
  have k := (A.prod L).finrank_range_add_finrank_ker
  rw [← eq,Submodule.finrank_map_subtype_eq] at k
  have d := D.finrank_range_add_finrank_ker
  have a := A.finrank_range_add_finrank_ker
  rw [rk,rk,← LinearMap.range_domRestrict]
  change _ = _ + finrank ℂ (LinearMap.range D)
  omega

theorem forward_test (A B : X →ₗ[ℂ] Y) :
    ∀ᶠ t : ℂ in cofinite, rk A ≤ rk (A + t • B) := by
  filter_upwards [affine_test A (-B) 0] with t h
  rwa [zero_smul,sub_zero,smul_neg,sub_neg_eq_add] at h

end

def PeakAt (r : Radial n) (b : V) :=
  ∀ y z, rk (model r y z) ≤ rk (model r r.y b)

theorem projection_near (h : PeakAt r b) :
    ∀ᶠ t : ℂ in cofinite, finrank ℂ (solutions r r.y b) ≤
      finrank ℂ (solutions r (r.y+t • b) b) := by
  let j : RadIndex n := (r.i,r.j,r.I)
  let A := weighted r.F j b
  filter_upwards [forward_test ((model r r.y b).prod (firstGrid n))
      (A.prod (0 : Grid n →ₗ[ℂ] Words n))] with t p
  have eq : (model r r.y b).prod (firstGrid n) + t • A.prod (0 : Grid n →ₗ[ℂ] Words n) =
      (model r (r.y+t • b) b).prod (firstGrid n) := by
    have f : model r (r.y+t • b) b = model r r.y b + t • A := by
      unfold model
      dsimp only
      rw [map_add,map_smul]
      unfold A j
      abel
    rw [f]
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl (show firstGrid n x + t • (0 : Words n) = _ by rw [smul_zero,add_zero];rfl)
  rw [eq,projected_rank,projected_rank] at p
  have d := h (r.y+t • b) b
  unfold solutions
  omega

theorem general_peak (h : rankChoice r.F r.y) : General (PeakAt r) := by
  obtain ⟨u,hu⟩ := h (r.i,r.j,r.I)
  refine ⟨⟨u,hu⟩,?_⟩
  intro v hv w
  have h0 := (inv_injective (G := ℂ)).tendsto_cofinite.eventually
    (affine_test (model r r.y v) (lastCheck w) 0)
  filter_upwards [h0,eventually_cofinite_ne 0] with t ht nt
  intro y z
  rw [zero_smul,sub_zero] at ht
  have eq : model r r.y v - t⁻¹ • lastCheck w = model r r.y (v - t⁻¹ • w) := by
    unfold model; dsimp only; rw [map_sub,map_smul];abel
  rw [eq] at ht
  apply ((hv y z).trans ht).trans
  apply rk_mono
  intro x hx
  obtain ⟨m,k,p,q⟩ := model_iff.mp (LinearMap.mem_ker.mpr hx)
  apply LinearMap.mem_ker.mp
  refine model_iff.mpr ⟨m,k,p,fun i => ?_⟩
  rw [sub_vecMul,smul_vecMul,sub_eq_zero]
  have o := q i
  rw [sub_vecMul,smul_vecMul,sub_eq_zero] at o
  rw [o,inv_smul_smul₀ nt]

end Rank41.Extn

#print axioms Rank41.Extn.general_peak
#print axioms Rank41.Extn.projection_near
