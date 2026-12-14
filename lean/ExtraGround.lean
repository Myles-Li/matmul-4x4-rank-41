import ExtraIsolate

/-! # Four matrices on a general hyperplane force all eight on a fixed plane -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


variable {F : Square ℂ (Fin 40)} {y z : V} {M : Mat4}

def filled (F : Square ℂ (Fin 40)) (J : Finset (Fin 40)) : Submodule ℂ V where
  carrier := {x | ∀ w : V, vecMulVec x w ∈ freeInputs F J}
  zero_mem' w := by rw [zero_vecMulVec]; exact Submodule.zero_mem _
  add_mem' {u v} h k w := by rw [add_vecMulVec]; exact Submodule.add_mem _ (h w) (k w)
  smul_mem' a v h w := by rw [smul_vecMulVec]; exact Submodule.smul_mem _ a (h w)

theorem filled_sub : filled F J ≤ ground F J := by
  intro u hu
  exact outer_in_carrier (z := u) (T := freeInputs F J)
    (by simp : (Pi.single 0 1 : V) ≠ 0) (hu _)

theorem filled_full (h : ground F J ≤ filled F J) :
    freeInputs F J = columnsIn (ground F J) := by
  refine le_antisymm (all_columns _) ?_
  intro B b
  rw [sum_columns B]
  exact Submodule.sum_mem _ fun i _ => h (b _) _

abbrev flatWall (F : Square ℂ (Fin 40)) (J : Finset (Fin 40)) := ann (ground F J)
abbrev fillWall (F : Square ℂ (Fin 40)) (J : Finset (Fin 40)) := ann (filled F J)

theorem cuts {D : Submodule ℂ V} (p : y ∈ ann D → ann D = ⊤)
    (h : 0 < finrank ℂ (D ⊓ perp y : Submodule ℂ V)) :
    finrank ℂ (D ⊓ perp y : Submodule ℂ V) < finrank ℂ D := by
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_of_ne inf_le_left
  intro e
  have m : y ∈ ann D := ann_iff.mpr fun _ hx =>
    (show _ ∈ D ⊓ perp y from e.ge hx).2
  have a := ann_dim D
  rw [p m,finrank_top,dimV] at a
  rw [e] at h
  omega

theorem four_fill (p : Outside (flatWall F) y) (q : Outside (fillWall F) y)
    (low : finrank ℂ (ground F J) ≤ 2)
    (t : 4 ≤ finrank ℂ (freeInputs F J ⊓ RowsOff y : Submodule ℂ Mat4)) :
    finrank ℂ (ground F J) = 2 ∧ freeInputs F J = columnsIn (ground F J) := by
  let K := ground F J ⊓ perp y
  have u : freeInputs F J ⊓ RowsOff y ≤ columnsIn K := by
    rintro B ⟨m,k⟩ v
    refine ⟨all_columns _ m _,?_⟩
    change y ⬝ᵥ (B *ᵥ v) = 0
    rw [dotProduct_mulVec,show vecMul y B = 0 from k,zero_dotProduct]
  have l := t.trans (Submodule.finrank_mono u)
  rw [columns_dim] at l
  have pos : 0 < finrank ℂ K := (show ∀ t : ℕ, 4 ≤ 4*t → 0<t by intros;omega) _ l
  have e : finrank ℂ K < finrank ℂ (ground F J) := cuts (p J) pos
  have dk : finrank ℂ K = 1 := by omega
  have eq := Submodule.eq_of_le_of_finrank_le u (by rw [columns_dim,dk]; exact t)
  have sub : K ≤ filled F J ⊓ perp y := by
    intro x hx
    exact ⟨fun w => (show vecMulVec x w ∈ freeInputs F J ⊓ RowsOff y from
      eq.ge (outer_columns hx w)).1,hx.2⟩
  have b := pos.trans_le (Submodule.finrank_mono sub)
  have a := cuts (D := filled F J) (y := y) (q J) b
  exact ⟨by omega,filled_full (Submodule.eq_of_le_of_finrank_le filled_sub (low.trans (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt b a)))).ge⟩

end Rank41.Extra

#print axioms Rank41.Extra.four_fill
