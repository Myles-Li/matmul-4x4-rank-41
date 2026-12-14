import HorizontalThree

/-! # A section adapted to intersections with the complementary space -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}

open Filter Topology Motion

theorem choose_more (d : Chart t) {v : V} (n : v ≠ 0) (W : Submodule ℂ Mat4) :
    ∃ b, Chosen d v b ∧ ∀ s, Peak (W ⊓ isolated r.F (perp v) s) b := by
  let S : Finset (Fin 40) ⊕ Finset (Fin 40) → Submodule ℂ Mat4
    | .inl s => W ⊓ isolated r.F (perp v) s
    | .inr s => isolated r.F (perp v) s
  obtain ⟨P,g,l⟩ := avoids (perp_dim n) (fixed r) (maximal S)
  obtain ⟨a,h⟩ := g.1
  have c : ∀ᶠ u in 𝓝[≠] (0 : ℂ), d.Good (r.y - u • a) := by
    simpa only [step,smul_neg,sub_eq_add_neg] using
      (eventually_nhdsWithin_of_eventually_nhds (s := ({0} : Set ℂ)ᶜ) (d.near (-a)))
  obtain ⟨u,k,e⟩ := (c.and ((g.2 _ h r.y).filter_mono (nhdsNE_le_cofinite 0))).exists
  obtain ⟨j,m,q⟩ := l _ e
  exact ⟨_,⟨k,m,q,fun s => j (.inr s)⟩,fun s => j (.inl s)⟩


variable {v : V} {s : Finset (Fin 40)}

theorem Row.both {x : Words 40} (h : Row r v b W x) (l : W ≤ columnsIn (perp v))
    (a : s ⊆ mask r x) :
    (cuts r (Section (perp v) b)).map (weight r x) ≤
      (sectionAt (W ⊓ isolated r.F (perp v) s) (perp b)).map (Slc.record r.F r.i r.j) := by
  intro w m
  obtain ⟨B,j,e⟩ := h.included m
  obtain ⟨C,k,f⟩ := h.control l a (fun _ z => z) m
  have p := Slc.record_inj r (f.trans e.symm)
  subst C
  exact ⟨_,⟨⟨j.1,k.1⟩,j.2⟩,e⟩

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.choose_more
#print axioms Rank41.Ten.Horizontal.Row.both
