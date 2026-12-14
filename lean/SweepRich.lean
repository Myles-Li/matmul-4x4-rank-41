import SweepFree

/-! # Six independent blocks in each plane passing the support tests -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


def onPlane (r : Radial 40) (D : Submodule ℂ V) :=
  (D.subtype.lcomp ℂ V).comp (applyMat.domRestrict (firstSlot r))

theorem plane_bound {D : Submodule ℂ V} (p : finrank ℂ D = 2) (r : Radial 40) :
    6 ≤ finrank ℂ (LinearMap.ker (onPlane r D)) := by
  have e := (onPlane r D).finrank_range_add_finrank_ker
  rw [first_dim] at e
  have l := (LinearMap.range (onPlane r D)).finrank_le
  rw [finrank_linearMap,dimV,p] at l
  omega

namespace Chart
variable {d} {b : V} {W : Submodule ℂ Mat4}

theorem Good.rich (g : d.Good b) (p : Captures t W) {x : TenSpace} (z : d.term x b = 0)
    (u : finrank ℂ (d.plane x) = 2) (q : ∀ I : Seven.Bad r, ¬ d.plane x ≤ I.space) :
    Seven.Rich W (d.plane x) := by
  let L := onPlane r (d.plane x)
  have k {M : firstSlot r} (h : M ∈ LinearMap.ker L) (a : V) :
      d.term x (vecMul a M.val) = 0 :=
    d.annihilates.mpr (fun v m => LinearMap.congr_fun (LinearMap.mem_ker.mp h) ⟨v,m⟩) a
  let H := ((blockMap r (d.term x)).comp (firstSlot r).subtype).domRestrict (LinearMap.ker L)
  have inj : Function.Injective H := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M a
    exact Subtype.ext (Subtype.ext (g.faithful z q M.val.property (k M.property) a))
  have l : LinearMap.range H ≤ W ⊓ columnsIn (d.plane x) := by
    rintro _ ⟨M,rfl⟩
    exact ⟨p _ (d.term_mem x) _ M.val.property (k M.property),d.columns x _⟩
  exact ⟨u,(plane_bound u r).trans
    ((LinearMap.finrank_range_of_inj inj).ge.trans (Submodule.finrank_mono l))⟩

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.Good.rich
