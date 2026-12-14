import SweepRich

/-! # The supporting planes are not confined to incidence with a line or a hyperplane -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} (d : Chart t)


theorem avoid_spaces {ι : Type} [Finite ι] {S : Submodule ℂ V}
    (D : ι → Submodule ℂ V) (h : ∀ i, ¬ S ≤ D i) :
    ∃ a ∈ S, ∀ i, a ∉ D i := by
  have l (i) : (D i).comap S.subtype ≠ ⊤ := by
    intro e
    apply h i
    intro x a
    exact (show (⟨x,a⟩ : S) ∈ (D i).comap S.subtype by rw [e];trivial)
  obtain ⟨a,p⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i => (D i).comap S.subtype) l
  exact ⟨_,a.property,p⟩

namespace Chart

include d in
theorem spread {W : Submodule ℂ Mat4} (p : Captures t W)
    (H : Submodule ℂ V) (z : H ≠ ⊤) (a : V) (n : a ≠ 0) :
    ∃ D, Seven.Rich W D ∧ ¬ D ≤ H ∧ a ∉ D := by
  let K : Option (Seven.Bad r) → Submodule ℂ V
    | none => H
    | some I => I.space
  have k (i) : K i ≠ ⊤ := by
    cases i with
    | none => exact z
    | some I => exact I.proper
  obtain ⟨b,g,l,u⟩ := Seven.off_walls n K k d.Good d.near (fun _ h => h.nz)
  obtain ⟨v,m,h⟩ := avoid_spaces K u
  have nv : v ≠ 0 := fun e => h none (e.symm ▸ H.zero_mem)
  obtain ⟨x,j,f,t⟩ := g.through m nv
  refine ⟨_,g.rich p j f (fun I c => h (some I) (c t)),fun c => h none (c t),?_⟩
  intro e
  exact l ((dotProduct_comm _ _).trans ((d.plane_iff x a).mp e b j))

end Chart

end Rank41.Ten

#print axioms Rank41.Ten.Chart.spread
