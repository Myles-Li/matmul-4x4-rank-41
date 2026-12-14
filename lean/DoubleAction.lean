import DoubleExact

/-! # Matched pairs are invariant under simultaneous shifts -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r}


namespace Chart
variable (d : Chart t)

def firstPart : d.thirdMatch →ₗ[ℂ] third t :=
  ((LinearMap.fst ℂ _ _).domRestrict d.thirdMatch).codRestrict _
    fun w => (match_iff.mp w.property).1.1

def lastPart : d.thirdMatch →ₗ[ℂ] third t :=
  ((LinearMap.snd ℂ _ _).domRestrict d.thirdMatch).codRestrict _
    fun w => (match_iff.mp w.property).1.2

theorem rise_val (v : third t) (x : fourth t) (e : x.val r.y = v.val) (a : V) :
    (d.move a v).val = x.val a := by
  have m : contract (third t) r.y x = v := Subtype.ext e
  have p : d.rise v = x := d.contraction_ranks.2.1.1 ((d.unit v).trans m.symm)
  exact LinearMap.congr_fun (congrArg Subtype.val p) a

set_option maxHeartbeats 800000 in
theorem simultaneous (w : d.thirdMatch) (a : V) :
    ((d.move a (d.firstPart w)).val,(d.move a (d.lastPart w)).val) ∈ d.thirdMatch := by
  obtain ⟨⟨x,z⟩,h,e⟩ := d.lift_four.ge w.property
  have m := (match_iff.mp h).1
  have i := d.rise_val (d.firstPart w) ⟨x,m.1⟩ (congrArg Prod.fst e) a
  have j := d.rise_val (d.lastPart w) ⟨z,m.2⟩ (congrArg Prod.snd e) a
  rw [i,j]
  exact (match_iff.mp h).2 a

def parallelShift (a : V) : End ℂ d.thirdMatch :=
  ((((third t).subtype.comp (d.move a)).comp d.firstPart).prod
    (((third t).subtype.comp (d.move a)).comp d.lastPart)).codRestrict _
      fun w => d.simultaneous w a

theorem split_first (a : V) (x : d.thirdMatch) :
    d.firstPart (d.parallelShift a x) = d.move a (d.firstPart x) := rfl

theorem split_last (a : V) (x : d.thirdMatch) :
    d.lastPart (d.parallelShift a x) = d.move a (d.lastPart x) := rfl

theorem match_ext {x z : d.thirdMatch} (p : d.firstPart x = d.firstPart z)
    (q : d.lastPart x = d.lastPart z) : x = z :=
  Subtype.ext (Prod.ext (congrArg Subtype.val p) (congrArg Subtype.val q))

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.simultaneous
#print axioms Rank41.Ten.Chart.match_ext
