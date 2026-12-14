import DoubleSeeds

/-! # A central vector separates all four shifts -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Chart
variable (d : Chart t)

set_option maxHeartbeats 800000 in
theorem seed_faithful {x : d.thirdMatch} (h : x.val ∈ centered d.thirdMatch r.y) (n : x ≠ 0) :
    Function.Injective (d.shift.flip x) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := ↥d.thirdMatch)
  apply (injective_iff_map_eq_zero _).mpr
  intro a z
  change d.shift a x = 0 at z
  have k : d.move a (d.firstPart x) = 0 := by rw [← d.shift_first,z,map_zero]
  have l : d.move a (d.lastPart x) = 0 := by rw [← d.shift_last,z,map_zero]
  have v : x.val.1 a = 0 := (d.read (d.firstPart x) a).symm.trans
    (LinearMap.congr_fun (congrArg Subtype.val k) r.y)
  have w : x.val.2 a = 0 := (d.read (d.lastPart x) a).symm.trans
    (LinearMap.congr_fun (congrArg Subtype.val l) r.y)
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp (d.seed_support h n v w)
  rw [map_smul,LinearMap.smul_apply,d.shift_unit] at z
  rw [(smul_eq_zero.mp z).resolve_right n,zero_smul]

set_option maxHeartbeats 800000 in
theorem faithful : ∃ x : d.thirdMatch, (d.firstPart x).val r.y = 0 ∧
    (d.lastPart x).val r.y = 0 ∧ Function.Injective (d.shift.flip x) := by
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := Twins (Tensor 40))
  have b : centered d.thirdMatch r.y ≠ ⊥ := by
    intro z
    have k := d.third_exact.2.1
    rw [z,finrank_bot] at k
    contradiction
  obtain ⟨x,h,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
  have z : (x.1 r.y,x.2 r.y) = (0,0) := h.2
  exact ⟨⟨x,h.1⟩,congrArg Prod.fst z,congrArg Prod.snd z,
    d.seed_faithful h (fun k => n (congrArg Subtype.val k))⟩

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.faithful
