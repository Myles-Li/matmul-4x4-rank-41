import ExtraBasis

/-! # A quadratic relation must survive outside the exceptional set -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


open Minor

theorem panel_full : finrank ℂ panelSpace = 21 := by
  have l : blends ⊤ ≤ panelSpace :=
    Submodule.span_le.mpr (by rintro _ ⟨x,_,y,rfl⟩; exact panel_mem _ _)
  have h := blends_size ⊤
  rw [finrank_top,dimT] at h
  have m := Submodule.finrank_mono l
  have t := space_cap
  omega

theorem independent_terms : LinearIndependent ℂ term := by
  rw [linearIndependent_iff_card_eq_finrank_span,pair_card]
  exact panel_full.symm

def outsideQuads (s : Split r) (b : V) := panelSpace ⊓ LinearMap.ker (screen r b s.restᶜ)

theorem free_squares (e : outsideQuads s b = ⊥) :
    LinearIndependent ℂ (coordinateMap s.restᶜ ∘ squares r b) := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  have k : ∑ p, c p • term p ∈ outsideQuads s b := by
    refine ⟨Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)),LinearMap.mem_ker.mpr ?_⟩
    rw [map_sum]
    have u (p : Poles.Pair) : screen r b s.restᶜ (term p) =
        (2 : ℂ) • (coordinateMap s.restᶜ ∘ squares r b) p := by
      funext i
      exact sumQuad_blend (sample r b) (slot p.val.1) (slot p.val.2) _
    simp_rw [map_smul,u,smul_comm (c _) (2 : ℂ)]
    rw [← Finset.smul_sum,h,smul_zero]
  rw [e,Submodule.mem_bot] at k
  exact Fintype.linearIndependent_iff.mp independent_terms c k

namespace Arc
variable (f : Arc s)

theorem necessary (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (peak : Peak r f.b) (e : Eligible (entries r.A) (entries r.N)) :
    outsideQuads s f.b ≠ ⊥ := by
  intro h
  let p (t : ℂ) := squares r (f.a + t • f.b)
  let d := fun i : Poles.Pair => wt i.val.1 + wt i.val.2
  have ind : ∃ t, LinearIndependent ℂ (coordinateMap s.restᶜ ∘ p t) :=
    leading_free (d := d) (fun i => (f.squares_runs i).map (coordinateMap s.restᶜ)) (free_squares h)
  have che := f.cheap pair_card (p := p) (d := d) f.squares_runs
    (fun t => s.square f.trial (f.finite t)) ind
  have exp := f.expensive fp fq peak e che
  exact (by decide : ¬33 ≤ 28) (exp.trans wt_sum.le)

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.necessary
