import SevenQuartic

/-! # Symmetries of quartic evaluations -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

def value (Q : reciprocal C) (a b c d : V) := d ⬝ᵥ fourth C Q a b c

theorem flip_first (g : Net C y) (Q : reciprocal C) (a b c d : V) :
    value Q a b c d = value Q b a c d := by
  unfold value
  rw [fourth_at,fourth_at,slot_eq g a b]

theorem flip_last (g : Net C y) (Q : reciprocal C) (a b c d : V) :
    value Q a b c d = value Q a b d c :=
  g.sym _ (Q.val (slot C a b)).property _ _

theorem flip_both (Q : reciprocal C) (a b c d : V) :
    value Q a b c d = value Q c d a b := Q.property (slot C c d) (slot C a b)

def Match (Q : reciprocal C) (a b c d : V) := value Q a b c d = value Q a c b d

theorem switch_mid {Q : reciprocal C} {a b c d : V} (h : Match Q a c b d) :
    Match Q a b c d := Eq.symm h

theorem switch_edge (g : Net C y) {Q : reciprocal C} {a b c d : V} (h : Match Q d b c a) :
    Match Q a b c d := by
  unfold Match at *
  rwa [flip_both Q d b c a,flip_first g Q c a,flip_last g Q a c,
    flip_both Q d c b a,flip_first g Q b a,flip_last g Q a b,eq_comm] at h

theorem switch_pair (g : Net C y) {Q : reciprocal C} {a b c d : V} (h : Match Q b a d c) :
    Match Q a b c d := by
  unfold Match at *
  rwa [flip_first g Q b a,flip_last g Q a b,flip_both Q b d] at h

theorem same_edge (g : Net C y) (Q : reciprocal C) (a b c : V) :
    Match Q a b c a := by
  unfold Match
  rw [flip_both Q a b c a,flip_first g Q c a,flip_last g Q a c]

end Rank41.Seven

#print axioms Rank41.Seven.switch_pair
