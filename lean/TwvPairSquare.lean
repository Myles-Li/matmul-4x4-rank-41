import TwvSplit

/-! # Polarization on two uncorrected coefficient rows -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {r : Radial n}


def Plain (F : Square ℂ (Fin n)) (i j : Fin n) (s : Datum n) : Prop :=
  Legal F i j s ∧ s.2 = 0

variable {F : Square ℂ (Fin n)} {i j : Fin n}

theorem Plain.raw_eq {s : Datum n} (l : Plain F i j s)
    {M : Mat4} (h : OpenSlot F i j M) (x : V) :
    raw F M (s.1 x) = vecMulVec x (decodeRow F M s) := by
  rw [l.1.2.2.2 M h x,l.2]
  simp

def outerTwo (x y : V) (p : PlaneRows) : Mat4 := vecMulVec x p.1 + vecMulVec y p.2

def readTwo (F : Square ℂ (Fin n)) (s t : Datum n) (M : Mat4) : PlaneRows :=
  (decodeRow F M s,decodeRow F M t)

theorem pair_square (h : Correct F) {z w : V} {s t : Datum n} {u : Words n}
    (a : Carries F i j (rowTerm z s + rowTerm w t) u)
    (b : Plain F i j s) (c : Plain F i j t)
    {M N : Mat4} (m : OpenSlot F i j M) (l : OpenSlot F i j N) :
    raw F N (diag F M u) =
      outerTwo (M *ᵥ z) (M *ᵥ w) (readTwo F s t N) +
      outerTwo (N *ᵥ z) (N *ᵥ w) (readTwo F s t M) := by
  rw [pair_identity a m,map_add,raw_ev h l,map_add,b.raw_eq l,c.raw_eq l,
    Matrix.mul_add,mul_vecMulVec,mul_vecMulVec,add_comm]
  rfl

theorem tile_outer (C D M : Mat4) (p : PlaneRows) (x v : V) :
    tile C D M p x *ᵥ v =
      outerTwo (M *ᵥ C *ᵥ v) (M *ᵥ D *ᵥ v) p *ᵥ x := by
  rw [tile_eq,hit_eq,add_mulVec,smul_mulVec,smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,
    outerTwo,add_mulVec,outer_apply,outer_apply,dotProduct_comm x,dotProduct_comm x]

end Rank41.Twv

#print axioms Rank41.Twv.Plain.raw_eq
#print axioms Rank41.Twv.pair_square
#print axioms Rank41.Twv.tile_outer
