import ExtraAugment

/-! # The augmented four-column frame is independent everywhere -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Face
variable (p : Face s) (f : Arc s)

def panelRows (t : ℂ) := p.inner (f.a+t • f.b) (f.u t)
def atTop := p.inner f.b f.v

def augmented (c w : V) (t : ℂ) :=
  augment w (fun i => Poles.rowsAt c f.b (p.panelRows f t i))

def upper (c w : V) :=
  augment w (fun i => Poles.rowsAt c (-f.a) (p.atTop f i))

theorem regular_frame {c d w : V} (m : B ∈ r.onPlane b) (h : FreeRow r.y b)
    (t : Trial r s) (e : Eligible (entries r.A) (entries r.N))
    (k : p.v ⬝ᵥ w = 1)
    (i : LinearIndependent ℂ (fun j => Poles.rowsAt c d (s.H b B (slot j)))) :
    LinearIndependent ℂ (augment w (fun j => Poles.rowsAt c d (p.inner b B j))) := by
  apply augment_free k
  · let L := (Poles.rowsAt c d).comp (s.H b B)
    have l : Submodule.span ℂ (Set.range (L ∘ slot)) ≤ LinearMap.range L :=
      Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact ⟨_,rfl⟩)
    have u := Submodule.finrank_mono l
    rw [finrank_span_eq_card (show LinearIndependent ℂ (L ∘ slot) from i),Fintype.card_fin] at u
    have a := L.finrank_range_add_finrank_ker
    rw [dimT] at a
    exact (p.base_independent b).map' L (Submodule.finrank_eq_zero.mp (by omega))
  exact fun j => project_zero (p.narrow t e m h (p.base_zero t e b j)) _ _

theorem uniform (i : Fin 4) :
    Runs (fun t => p.panelRows f t i) (f.d + depth i) (p.atTop f i) :=
  p.inner_run f.trial.g.cov _ _ f.curve i

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Face.regular_frame
#print axioms Rank41.Extra.Face.uniform
