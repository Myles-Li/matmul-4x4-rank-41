import HorizontalLimit

/-! # A generic two-plane section detects the whole three-space -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion

namespace Horizontal
variable {B D : Submodule ℂ V} {W : Submodule ℂ Mat4} {b : V}


open Motion Filter Topology

def Section (D : Submodule ℂ V) (b : V) := D ⊓ perp b

theorem section_dim (m : finrank ℂ D = 3) (k : b ∉ ann D) :
    finrank ℂ (Section D b) = 2 := by
  have l : D ⊓ perp b < D := lt_of_le_not_ge inf_le_left fun q =>
    k (ann_iff.mpr (fun _ h => (q h).2))
  have a := Submodule.finrank_lt_finrank_of_lt l
  have e := Twv.balance D (dotLeft b)
  have u := (D.map (dotLeft b)).finrank_le
  rw [finrank_self] at u
  rw [m] at e a
  exact (show ∀ i j : ℕ, i+j=3 → j<3 → i≤1 → j=2 by intros;omega) _ _ e a u

theorem avoids {ι : Type} [Finite ι] (m : finrank ℂ D = 3) (E : ι → Submodule ℂ V)
    {Q : V → Prop} (g : General Q) :
    ∃ P, General P ∧ ∀ b, P b → Q b ∧ finrank ℂ (Section D b) = 2 ∧
      ∀ i, Section D b ≤ E i → D ≤ E i := by
  let I := {i // finrank ℂ (D ⊓ E i : Submodule ℂ V) = 2}
  have j : ann D ≠ ⊤ := by
    intro e
    have a := ann_dim D
    rw [e,m,finrank_top,dimV] at a
    contradiction
  have h (i : I) : ann (D ⊓ E i.val) ≠ ⊤ := by
    intro e
    have a := ann_dim (D ⊓ E i.val)
    rw [e,i.property,finrank_top,dimV] at a
    contradiction
  refine ⟨_,(g.avoid (fun _ : Unit => ann D) (fun _ => j)).avoid _ h,fun b q => ⟨q.1.1,?_⟩⟩
  have a := section_dim m (q.1.2 ())
  refine ⟨a,fun i e => ?_⟩
  have l : Section D b ≤ D ⊓ E i := le_inf inf_le_left e
  by_contra n
  have u := Submodule.finrank_lt_finrank_of_lt
    (show D ⊓ E i < D from lt_of_le_not_ge inf_le_left fun k => n (k.trans inf_le_right))
  have f := Submodule.finrank_mono l
  have y : finrank ℂ (D ⊓ E i : Submodule ℂ V) = 2 := by omega
  apply q.2 ⟨i,y⟩
  have k := Submodule.eq_of_le_of_finrank_le l (by omega)
  exact ann_iff.mpr fun _ z => (k.ge z).2

end Horizontal
end Rank41.Ten

#print axioms Rank41.Ten.Horizontal.avoids
