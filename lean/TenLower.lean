import TenDetection

/-! # At least twelve dimensions in degree five -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Chart
variable (d : Chart t)

theorem decode_exists : ∃ L : FormsDual 1 →ₗ[ℂ] Datum 40,
    ∀ s ∈ t.sliceSpace, L (d.code s) = s := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Datum 40)
  let P := d.code.domRestrict t.sliceSpace
  have i : Function.Injective P := by
    apply (injective_iff_map_eq_zero _).mpr
    intro s h
    exact Subtype.ext (d.code_inj s.property h)
  obtain ⟨L,h⟩ := P.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr i)
  exact ⟨t.sliceSpace.subtype.comp L,fun s m =>
    congrArg Subtype.val (LinearMap.congr_fun h ⟨s,m⟩)⟩

def decode := d.decode_exists.choose

theorem decode_at {s : Datum 40} (m : s ∈ t.sliceSpace) :
    d.decode (d.code s) = s := d.decode_exists.choose_spec s m

theorem restore {w : FormsDual 2} (m : w ∈ d.tensors) :
    extend d.decode w ∈ t.pool ∧ (extend d.decode w = 0 → w = 0) := by
  obtain ⟨T,h,k⟩ := (d.tensors_iff w).mp m
  have z : extend d.decode w = T := LinearMap.ext fun a => by
    rw [extend_at,← k,d.decode_at (((t.pool_iff _).mp h).2 a)]
  rw [z]
  refine ⟨h,fun e => down_inj 1 ?_⟩
  rw [map_zero]
  apply LinearMap.ext
  intro a
  rw [← k,e,LinearMap.zero_apply,map_zero]; rfl

include d in
theorem lower : 12 ≤ finrank ℂ (fifth t) := by
  obtain ⟨p⟩ := d.table
  have a : Encoding p.equations 0 t.pool d.decode :=
    ⟨fun _ h => (d.restore (p.inside h)).1,fun _ h => (d.restore (p.inside h)).2⟩
  exact a.lower p.good

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.decode_at
#print axioms Rank41.Ten.Chart.lower
