import ExtraWeight

/-! # Output capacity under a six-dimensional restriction in either slot -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem shelf (t : finrank ℂ (testsOn r.F J) ≤ 1) :
    J.card + finrank ℂ (outKer r.F J) ≤ 25 := by
  let A := LinearMap.range ((out r.F).domRestrict (supportedOff J))
  have x : orthMat A ≤ testsOn r.F J := by
    intro C h i hi
    have m : r.F.output i ∈ A := by
      have e : (Pi.single i 1 : Words 40) ∈ supportedOff J :=
        (off_iff _ _).mpr fun j hj => Pi.single_eq_of_ne (by rintro rfl; contradiction) _
      refine ⟨⟨_,e⟩,?_⟩
      change ∑ j, (Pi.single i 1 : Words 40) j • r.F.output j = _
      simp [Pi.single_apply,ite_smul]
    rw [pairing_swap]
    rw [orthMat_iff] at h
    exact h _ m
  have a := (Submodule.finrank_mono x).trans t
  have u := orthMat_dim A
  have e := off_bound r.F J
  rw [Fintype.card_fin] at e
  change J.card + finrank ℂ A + finrank ℂ (outKer r.F J) = 40 at e
  have y := (show ∀ b d : ℕ, b + d = 16 → d ≤ 1 → 15 ≤ b by intros; omega) _ _ u a
  exact (show ∀ a b c : ℕ, a+b+c=40 → 15 ≤ b → a+c ≤ 25 by intros; omega) _ _ _ e y

theorem right_shelf (d : 10 ≤ finrank ℂ (freeInputs r.F J)) :
    J.card + finrank ℂ (outKer r.F J) ≤ 25 :=
  shelf (scarce_tests r.correct (by decide) J d (fun _ h => h))

def untouched (r : Radial 40) (J : Finset (Fin 40)) : Submodule ℂ Mat4 :=
  LinearMap.ker (LinearMap.pi fun i : ↥J => r.F.left i)

theorem left_shelf (d : 10 ≤ finrank ℂ (untouched r J)) :
    J.card + finrank ℂ (outKer r.F J) ≤ 25 := by
  have m : (untouched r J).map trMat ≤ freeInputs r.F.transpose J := by
    rintro _ ⟨M,h,rfl⟩ i hi
    change r.F.left i M.transpose.transpose = 0
    rw [transpose_transpose]
    exact congrFun (LinearMap.mem_ker.mp h) ⟨i,hi⟩
  have e : 10 ≤ finrank ℂ (freeInputs r.F.transpose J) :=
    d.trans ((tr_dim _).ge.trans (Submodule.finrank_mono m))
  apply shelf
  rw [← tr_dim]
  apply scarce_tests (transpose_correct r.correct) (by decide) J e
  rintro _ ⟨C,h,rfl⟩ i hi
  change ∑ k, ∑ j, r.F.output i j k * C j k = 0
  rw [Finset.sum_comm]
  exact h _ hi

end Rank41.Extra

#print axioms Rank41.Extra.left_shelf
#print axioms Rank41.Extra.right_shelf
