import ExtraRowChoice

/-! # Degree bookkeeping and a section of the quotient -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


def replacement (d : ℕ) (δ : Fin 4 → ℕ) (j i : Fin 4) := if i = j then d else δ i

theorem replacement_eq (d : ℕ) (δ : Fin 4 → ℕ) (j : Fin 4) :
    d ≤ ∑ i, replacement d δ j i ∧ (∑ i, replacement d δ j i) + δ j - d = ∑ i, δ i := by
  have a : replacement d δ j j ≤ ∑ i, replacement d δ j i :=
    Finset.single_le_sum (f := replacement d δ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have e (i) : replacement d δ j i + (if i = j then δ j else 0) =
      δ i + (if i = j then d else 0) := by
    by_cases h : i = j <;> simp [h,replacement,add_comm]
  have k := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => e i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at k
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at k
  rw [replacement,if_pos rfl] at a
  omega

theorem minor_runs {P W : ℂ → Mat4} {Q B : Mat4} {d : ℕ} {δ : Fin 4 → ℕ}
    (p : ∀ i j, Runs (fun t => P t i j) (δ j) (Q i j))
    (w : Runs W d B) (j : Fin 4) :
    Runs (fun t => cofactor (P t) (W t) j) (∑ i, replacement d δ j i) (cofactor Q B j) := by
  apply run_pi
  intro i
  simp only [cofactor,Matrix.cramer_apply]
  apply run_det
  intro l a
  by_cases e : a = j
  · subst a
    simp only [Matrix.updateCol_self,replacement,if_true]
    exact w.map (Extn.entry i l)
  simp only [Matrix.updateCol_ne e,replacement,if_neg e]
  exact p _ _

namespace Arc
variable (f : Arc s)
def layout (k : Fin 4 → Pick) (t : ℂ) : Mat4 := Matrix.of fun i j => f.rowChoice t (k j) i

theorem matrix_run (k : Fin 4 → Pick) : ∃ Q : Mat4,
    ∀ i j, Runs (fun t => f.layout k t i j) (f.weight (k j)) (Q i j) := by
  choose v h using fun j => f.row_run (k j)
  exact ⟨Matrix.of fun i j => v j i,fun i j => (h j).map (LinearMap.proj i)⟩

theorem section_run {a : ℂ} {x : Words 40} (h : s.Z (f.u a) x = 0) :
    ∃ (W : ℂ → Mat4) (D : Mat4), Runs W f.d D ∧ W a = 0 ∧
      ∀ t, s.effects.mkQ (W t) = s.Z (f.u t) x := by
  obtain ⟨L,g⟩ := s.effects.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr s.effects.mkQ_surjective)
  refine ⟨_,_,((f.syn_runs x).map s.effects.mkQ).map L,?_,fun t => LinearMap.congr_fun g _⟩
  exact (congrArg L h).trans (map_zero _)

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.section_run
#print axioms Rank41.Extra.minor_runs
#print axioms Rank41.Extra.replacement_eq
