import MinorGrid

/-! # Quadrics forced by a second multiplier -/

noncomputable section
namespace Rank41.Minor
open Module Matrix Rank41.Incidence

open Radial Motion Filter


open Extn Poles
variable {n : ℕ} {r : Radial n} {b : V} {B C : r.pairSpace}

def batch (r : Radial n) (B C : r.pairSpace) := missed r B ∩ missed r C

def gaps (r : Radial n) (b : V) (B C : r.pairSpace) : Submodule ℂ Quad :=
  panelSpace ⊓ LinearMap.ker ((coordinateMap (batch r B C)ᶜ).comp (sumQuad (sample r b)))

theorem gap_cost (l : LinearIndependent ℂ (squares r b)) (B C : r.pairSpace) :
    finrank ℂ (gaps r b B C) ≤ (batch r B C).card := by
  let L := sumQuad (sample r b)
  let s := batch r B C
  let G := gaps r b B C
  let _ := Module.addCommMonoidToAddCommGroup ℂ (M := G)
  let A := ((coordinateMap s).comp L).domRestrict G
  have i : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro X e
    have z : L X.val = 0 := by
      funext j
      by_cases h : j ∈ s
      · exact congrFun e ⟨j,h⟩
      have k : coordinateMap sᶜ (L X.val) = 0 := X.property.2
      exact congrFun k ⟨j,Finset.mem_compl.mpr h⟩
    have p : X.val ∈ panelSpace ⊓ LinearMap.ker (sumQuad (sample r b)) :=
      ⟨X.property.1,z⟩
    rw [complete l,Submodule.mem_bot] at p
    exact Subtype.ext p
  have h := LinearMap.finrank_le_finrank_of_injective i
  rw [finrank_pi,Fintype.card_coe] at h
  exact h

theorem gap_minor (g : r.Covered)
    {x y z w : T} (h : r.shot b B x = r.shot b C z)
    (k : r.shot b B y = r.shot b C w) : minor x y z w ∈ gaps r b B C := by
  refine ⟨panelSpace.sub_mem (panel_mem _ _) (panel_mem _ _),LinearMap.mem_ker.mpr ?_⟩
  funext i
  change sample r b i.val (minor x y z w (sample r b i.val)) = 0
  by_cases a : i.val ∈ r.I
  · have q : sample r b i.val = 0 := LinearMap.ext (fun _ => read_off _ a)
    rw [q,LinearMap.zero_apply]
  rw [← sample_shot g _ B,← sample_shot g _ C] at h k
  apply matched_minor h k
  by_contra! bad
  exact Finset.mem_compl.mp i.property (Finset.mem_inter.mpr
    ⟨missed_word.mpr ⟨bad.1,a⟩,missed_word.mpr ⟨bad.2,a⟩⟩)

end Rank41.Minor

#print axioms Rank41.Minor.gap_cost
#print axioms Rank41.Minor.gap_minor
