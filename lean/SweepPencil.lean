import SweepOpen

/-! # A second vanishing direction through any prescribed point -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


namespace Chart
variable {d} {b : V} (g : d.Good b)

include g

theorem Good.singular {S : Submodule ℂ V} (h : 2 ≤ finrank ℂ S) :
    ∃ c ∈ S, c ≠ 0 ∧ ∃ x, x ≠ 0 ∧ d.family x b = 0 ∧ d.family x c = 0 := by
  let A := LinearMap.ker (d.family.flip b)
  let B := LinearMap.ker (d.radial b)
  have a : 4 ≤ finrank ℂ A := by
    have k := (d.family.flip b).finrank_range_add_finrank_ker
    have v := (LinearMap.range (d.family.flip b)).finrank_le
    rw [show finrank ℂ TenSpace = 10 by simp [TenSpace]] at k
    rw [show finrank ℂ Six = 6 by simp [Six]] at v
    unfold A
    omega
  have l : finrank ℂ B ≤ 4 := by
    have k := (d.radial b).finrank_range_add_finrank_ker
    rw [show finrank ℂ Six = 6 by simp [Six]] at k
    have f := g.full
    unfold rk at f
    unfold B
    omega
  let L (c : V) : A →ₗ[ℂ] B := ((d.family.flip c).domRestrict A).codRestrict _ fun x =>
    d.radial_zero (x := x.val) (b := b) x.property c
  obtain ⟨u,j,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show S ≠ ⊥ by intro e;rw [e,finrank_bot] at h;contradiction)
  have s : ¬ S ≤ ray u := fun p => by
    have z := h.trans (Submodule.finrank_mono p)
    rw [ray,finrank_span_singleton n] at z
    contradiction
  obtain ⟨w,k,m⟩ := SetLike.not_le_iff_exists.mp s
  rcases singular_member (L u) (L w) (by omega) (l.trans a) with
    ⟨x,nx,z⟩|⟨c,x,nx,z⟩
  · exact ⟨u,j,n,x.val,fun e => nx (Subtype.ext e),x.property,congrArg Subtype.val z⟩
  refine ⟨w - c • u,S.sub_mem k (S.smul_mem c j),sub_ne_zero.mpr
    (fun e => m (Submodule.mem_span_singleton.mpr ⟨c,e.symm⟩)),x.val,
    fun e => nx (Subtype.ext e),x.property,?_⟩
  rw [map_sub,map_smul,sub_eq_zero]
  exact congrArg Subtype.val z

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Good.singular
