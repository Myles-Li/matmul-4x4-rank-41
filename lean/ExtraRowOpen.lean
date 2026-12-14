import ExtraLineSlot

/-! # Preserving independent rows on a general plane -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


variable {ι : Type} [Fintype ι] {k : ι → Fin 6} {η : ι → V}

def GoodRows (s : Split r) (k : ι → Fin 6) (η : ι → V) (b : V) :=
  finrank ℂ (r.onPlane b) = 1 ∧ ∃ B ∈ r.onPlane b, B ≠ 0 ∧ SelectedRows s b B k η

theorem row_open (q : Trial r s) (w : ∃ b, GoodRows s k η b) : General (GoodRows s k η) := by
  classical
  refine ⟨w,?_⟩
  rintro b ⟨e,B,m,n,h⟩ a
  obtain ⟨u,d,v,p,z,t,l,g⟩ := pencil_curve q a b
  let A := fun c : ℂ => fun i => vecMul (η i) (s.H (a+c • b) (u c) (slot (k i)))
  let y := fun i => vecMul (η i) (s.H b v (slot (k i)))
  let δ := fun i => d + wt (k i)
  have R (i) : Runs (fun c => A c i) (δ i) (y i) :=
    (body_runs s q.g.cov a b p (k i)).map (atRow (η i))
  obtain ⟨c,xc⟩ := leading_free (p := A) R (h.same m n e l z)
  have j := (neg_injective (G := ℂ)).tendsto_cofinite.eventually
    (regular_independence (p := A) R xc)
  filter_upwards [simple_kernel q e a,j] with x hx ix
  rw [sub_eq_add_neg,← neg_smul] at hx ⊢
  exact ⟨hx,u (-x),g _,t _,ix⟩

omit [Fintype ι] in
theorem GoodRows.apply (h : GoodRows s k η b) (m : B ∈ r.onPlane b) (n : B ≠ 0) :
    SelectedRows s b B k η := by
  obtain ⟨d,_,a,c,g⟩ := h
  exact g.same a c d m n

end Rank41.Extra

#print axioms Rank41.Extra.row_open
#print axioms Rank41.Extra.GoodRows.apply
