import SevenFlip

/-! # Twenty tests for full symmetry -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

abbrev Edge := PairsOf 4
def code (p : Edge) := 4 * p.val.1.val + p.val.2.val
abbrev Choice := {p : Edge × Edge // code p.1 ≤ code p.2 ∧
  ¬ (p.1.val = (0,3) ∧ p.2.val = (1,2))}

theorem twenty : Fintype.card Choice = 20 := by decide

def axis (i : Fin 4) : V := Pi.single i 1

def atFour (C : Submodule ℂ (End ℂ V)) (a b c d : V) : reciprocal C →ₗ[ℂ] ℂ :=
  (slot C c d).comp ((LinearMap.applyₗ (slot C a b)).domRestrict (reciprocal C))

def condition (C : Submodule ℂ (End ℂ V)) (p : Choice) : reciprocal C →ₗ[ℂ] ℂ :=
  let a := axis p.val.1.val.1
  let b := axis p.val.2.val.1
  let c := axis p.val.2.val.2
  let d := axis p.val.1.val.2
  atFour C a b c d - atFour C a c b d

def admissible (C : Submodule ℂ (End ℂ V)) := LinearMap.ker (LinearMap.pi (condition C))

theorem condition_hit {Q : reciprocal C} (h : Q ∈ admissible C) {p q : Edge}
    (l : code p ≤ code q) (e : ¬ (p.val = (0,3) ∧ q.val = (1,2))) :
    Match Q (axis p.val.1) (axis q.val.1) (axis q.val.2) (axis p.val.2) :=
  sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp h) ⟨(p,q),l,e⟩)

theorem matched (g : Net C y) {Q : reciprocal C} (h : Q ∈ admissible C) (p q : Edge) :
    Match Q (axis p.val.1) (axis q.val.1) (axis q.val.2) (axis p.val.2) := by
  have aux (u v : Edge) (l : code u ≤ code v) :
      Match Q (axis u.val.1) (axis v.val.1) (axis v.val.2) (axis u.val.2) := by
    by_cases e : u.val = (0,3) ∧ v.val = (1,2)
    · rw [e.1,e.2]
      have a := condition_hit h (p := ⟨(0,2),by decide⟩) (q := ⟨(1,3),by decide⟩)
        (by decide) (by decide)
      have b := condition_hit h (p := ⟨(0,1),by decide⟩) (q := ⟨(2,3),by decide⟩)
        (by decide) (by decide)
      change value Q (axis 0) (axis 1) (axis 3) (axis 2) =
        value Q (axis 0) (axis 3) (axis 1) (axis 2) at a
      change value Q (axis 0) (axis 2) (axis 3) (axis 1) =
        value Q (axis 0) (axis 3) (axis 2) (axis 1) at b
      rw [flip_last g _ _ (axis 1)] at a
      rw [flip_last g _ _ (axis 2),flip_last g _ _ (axis 3)] at b
      exact a.trans b.symm
    exact condition_hit h l e
  rcases le_total (code p) (code q) with l|l
  · exact aux p q l
  exact switch_pair g (aux q p l)

end Rank41.Seven

#print axioms Rank41.Seven.matched
#print axioms Rank41.Seven.twenty
