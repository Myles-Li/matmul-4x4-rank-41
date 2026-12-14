import HorizontalSection

/-! # Choosing a section adapted to every support -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


open Filter Topology Motion

def fixed (r : Radial 40) (s : Finset (Fin 40)) :=
  ⨅ M : ↥(firstSlot r ⊓ firstZero r.F s : Submodule ℂ Mat4), LinearMap.ker M.val.mulVecLin

theorem fixed_iff {s : Finset (Fin 40)} :
    D ≤ fixed r s ↔ firstSlot r ⊓ firstZero r.F s ≤ vanishOn D := by
  rw [fixed,le_iInf_iff]
  constructor
  · intro h M m
    exact vanishOn_iff.mpr fun _ k => h ⟨M,m⟩ k
  intro h M x k
  exact vanishOn_iff.mp (h M.property) _ k

structure Chosen (d : Chart t) (v b : V) : Prop where
  good : d.Good b
  dim : finrank ℂ (Section (perp v) b) = 2
  fixed_on : ∀ s, Section (perp v) b ≤ fixed r s → perp v ≤ fixed r s
  peak : ∀ s, Peak (isolated r.F (perp v) s) b

theorem choose (d : Chart t) {v : V} (n : v ≠ 0) (W : Submodule ℂ Mat4) :
    ∃ b, Chosen d v b ∧ Peak W b := by
  let S : Option (Finset (Fin 40)) → Submodule ℂ Mat4
    | none => W
    | some s => isolated r.F (perp v) s
  obtain ⟨P,g,l⟩ := avoids (perp_dim n) (fixed r) (maximal S)
  obtain ⟨a,h⟩ := g.1
  have c : ∀ᶠ u in 𝓝[≠] (0 : ℂ), d.Good (r.y - u • a) := by
    simpa only [step,smul_neg,sub_eq_add_neg] using
      (eventually_nhdsWithin_of_eventually_nhds (s := ({0} : Set ℂ)ᶜ) (d.near (-a)))
  obtain ⟨u,k,e⟩ := (c.and ((g.2 _ h r.y).filter_mono (nhdsNE_le_cofinite 0))).exists
  obtain ⟨j,m,q⟩ := l _ e
  exact ⟨_,⟨k,m,q,fun s => j (some s)⟩,j none⟩

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.choose
