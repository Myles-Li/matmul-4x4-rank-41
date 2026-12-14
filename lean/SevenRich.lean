import SevenBlockMap

/-! # A support with faithful readings supplies six dimensions -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y}

namespace Presentation
variable (p : Presentation r m)

def Free (p : Presentation r m) (x : X) :=
  ∀ M : firstSlot r, Twv.diag r.F M.val (p.u x) = 0 → M.val = 0

theorem rich (x : X) (d : rk (m.p x) = 2) (free : p.Free x) :
    Rich p.physical (LinearMap.range (m.p x)) := by
  let D := LinearMap.range (m.p x)
  let L := (D.subtype.lcomp ℂ V).comp (applyMat.domRestrict (firstSlot r))
  have k {M : firstSlot r} (h : M ∈ LinearMap.ker L) (a : V) :
      M.val *ᵥ m.p x a = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp h) ⟨_,⟨a,rfl⟩⟩
  have z : 6 ≤ finrank ℂ (LinearMap.ker L) := by
    have e := L.finrank_range_add_finrank_ker
    rw [first_dim] at e
    have l := (LinearMap.range L).finrank_le
    rw [finrank_linearMap,dimV,show finrank ℂ D = 2 from d] at l
    omega
  let H := ((p.block (m.p x)).comp (firstSlot r).subtype).domRestrict (LinearMap.ker L)
  have inj : Function.Injective H := by
    apply (injective_iff_map_eq_zero _).mpr
    intro M a
    apply Subtype.ext
    apply Subtype.ext
    apply free M.val
    rw [p.simple (k M.property),show p.block (m.p x) M.val.val = 0 from a]
    exact map_zero (Slc.record r.F r.i r.j)
  have h : m.p x ∈ C := m.sur.le ⟨x,rfl⟩
  have j : LinearMap.range H ≤ p.physical ⊓ columnsIn D := by
    rintro _ ⟨M,rfl⟩
    exact ⟨p.contains M.val.property h (k M.property),p.block_columns h _⟩
  exact ⟨d,z.trans ((LinearMap.finrank_range_of_inj inj).ge.trans (Submodule.finrank_mono j))⟩

end Presentation

end Rank41.Seven

#print axioms Rank41.Seven.Presentation.rich
