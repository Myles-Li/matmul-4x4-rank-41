import SlopeWalls

/-! # Every scalar direction has a nonzero tensor -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


namespace Chart

theorem in_cut : ∃ Z ∈ cut t d.j, Z ≠ 0 := by
  let _ := tensor_finite (n := 40)
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Tensor 40)
  let P := LinearMap.fst ℂ (Tensor 40) (Tensor 40)
  have l : d.secondMatch.map P ≤ t.pool := by
    rintro _ ⟨⟨A,B⟩,p,rfl⟩
    exact (d.second_iff.mp p).1
  have n : d.secondMatch ⊓ LinearMap.ker P ≠ ⊥ := by
    intro e
    have h := Twv.balance d.secondMatch P
    rw [e,finrank_bot,add_zero,d.third_exact.1] at h
    have a := Submodule.finrank_mono l
    rw [d.size,h] at a
    contradiction
  obtain ⟨⟨T,Z⟩,⟨m,j⟩,q⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  have u : T = 0 := j
  refine ⟨Z,⟨(d.second_iff.mp m).2.1,LinearMap.mem_ker.mpr (LinearMap.ext fun c => ?_)⟩,
    fun e => q (Prod.ext u e)⟩
  have v := (d.second_iff.mp m).2.2 c
  rw [u,LinearMap.zero_apply,map_zero,zero_add] at v
  exact v

theorem plane_mem {Z : Tensor 40} (k : Z ∈ cut t d.j) :
    LinearMap.range (shape 40 d.f Z) ≤ d.direction := by
  rintro _ ⟨a,rfl⟩
  exact ⟨_,cut_at k a,rfl⟩

theorem section_dim : finrank ℂ (sectionSpace t d.j d.f) = finrank ℂ (cut t d.j) := by
  let _ := tensor_finite (n := 40)
  have k : cut t d.j ⊓ LinearMap.ker (shape 40 d.f) = ⊥ := by
    apply bot_unique
    intro Z h
    apply LinearMap.ext
    intro a
    have v := cut_at h.1 a
    exact d.joint_faith d.joint v.1 (LinearMap.congr_fun (LinearMap.mem_ker.mp h.2) a) v.2
  have l := Twv.balance (cut t d.j) (shape 40 d.f)
  rwa [k,finrank_bot,add_zero] at l

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.in_cut
#print axioms Rank41.Ten.Chart.section_dim
