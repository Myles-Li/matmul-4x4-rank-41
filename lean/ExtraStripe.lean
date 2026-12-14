import ExtraCoupled

/-! # All coordinate slices have the same matrix factor -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


abbrev rowSlice (H : T →ₗ[ℂ] Mat4) (i j : Fin 4) : Extn.Form :=
  (Extn.entry i j).comp H

def stripe (H : T →ₗ[ℂ] Mat4) (Q : Extn.Quad) (i : Fin 4) : Fin 4 → T :=
  fun j => Q (rowSlice H i j)

theorem extract {H : T →ₗ[ℂ] Mat4} {Q : Extn.Quad} (q : Extn.Sym Q) (R : T →ₗ[ℂ] V)
    (i j k : Fin 4) :
    contract Q (fun x y => vecMulVec (R x) (Pi.single i 1) * H y) k j =
      R (stripe H Q i j) k := by
  rw [contract_entry]
  simp only [vecMulVec_mul,single_vecMul,one_smul,vecMulVec_apply]
  let l : Extn.Form := (LinearMap.proj k).comp R
  exact (contract_mul Q l (rowSlice H i j)).trans (q _ _)

def InStripe (r : Radial 40) (b : V) (C : Mat4) (X : Fin 4 → T) :=
  ∃ a d : ℂ, ∀ j, rim r b (X j) = a • (fun k => C k j) ∧ head (X j) = d • (fun k => C k j)

open Minor

theorem Stage.align (p : Stage s b B) (two : r.I.card = 2)
    (inH : ∀ x, s.H b B x ∈ allowed r.F (place r s.block J))
    (move : CanShift s b B J) {Q : Extn.Quad} (q : Q ∈ outsideQuads s b) (i : Fin 4) :
    InStripe r b (source s J) (stripe (s.H b B) Q i) := by
  have sym : Extn.Sym Q := blends_sym ⊤ (in_panel Q q.1)
  obtain ⟨a,t⟩ := Submodule.mem_span_singleton.mp (p.coupled two inH move q (Pi.single i 1) 0)
  obtain ⟨d,u⟩ := Submodule.mem_span_singleton.mp (p.coupled two inH move q 0 (Pi.single i 1))
  simp only [tilt_eq,vecMulVec_zero,add_zero,zero_add] at t u
  refine ⟨a,d,fun j => ⟨?_,?_⟩⟩
  · funext k
    rw [← extract sym]
    exact congrArg (fun M : Mat4 => M k j) t.symm
  · funext k
    rw [← extract sym]
    exact congrArg (fun M : Mat4 => M k j) u.symm

end Rank41.Extra

#print axioms Rank41.Extra.Stage.align
