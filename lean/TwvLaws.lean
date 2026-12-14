import TwvDatum

/-! # The simultaneous equations form linear subspaces -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
variable {n : ℕ} {F : Square ℂ (Fin n)} {i j : Fin n}


theorem legal_zero : Legal F i j 0 := by
  simp [Legal,active,decodeRow]

theorem Legal.add {s t : Datum n} (a : Legal F i j s) (b : Legal F i j t) :
    Legal F i j (s+t) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    simp [active,(a.1 x).1,(b.1 x).1,(a.1 x).2,(b.1 x).2]
  · intro c x y
    simp only [Prod.snd_add,LinearMap.add_apply,a.2.1 c x y,b.2.1 c x y]
  · intro c x
    simp only [Prod.snd_add,LinearMap.add_apply,map_add,Finset.sum_add_distrib,
      a.2.2.1 c x,b.2.2.1 c x,zero_add]
  intro M h x
  simp only [Prod.fst_add,Prod.snd_add,LinearMap.add_apply,map_add,
    a.2.2.2 M h x,b.2.2.2 M h x,decode_add,vecMulVec_add]
  abel

theorem Legal.smul {s : Datum n} (a : Legal F i j s) (l : ℂ) :
    Legal F i j (l • s) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    simp [active,(a.1 x).1,(a.1 x).2]
  · intro c x y
    change l • s.2 y _ = l • s.2 x _
    rw [a.2.1]

  · intro c x
    simp only [Prod.smul_snd,LinearMap.smul_apply,map_smul,← Finset.smul_sum,
      a.2.2.1 c x,smul_zero]
  intro M h x
  change raw F M (l • s.1 x) = vecMulVec x (decodeRow F M (l • s)) + l • s.2 x M
  rw [map_smul,a.2.2.2 M h x,decode_smul,vecMulVec_smul,smul_add]

def legalSpace (F : Square ℂ (Fin n)) (i j : Fin n) : Submodule ℂ (Datum n) where
  carrier := Legal F i j
  zero_mem' := legal_zero
  add_mem' := fun a b => Legal.add a b
  smul_mem' := fun l _ a => Legal.smul a l

theorem block_add (F : Square ℂ (Fin n)) (M : Mat4) (T U : Tensor n) :
    blocks F M (T+U) = blocks F M T + blocks F M U := by
  ext k j
  exact congrFun (decode_add F M (T (Pi.single k 1)) (U (Pi.single k 1))) j

theorem block_smul (F : Square ℂ (Fin n)) (M : Mat4) (T : Tensor n) (l : ℂ) :
    blocks F M (l • T) = l • blocks F M T := by
  ext k j
  exact congrFun (decode_smul F M (T (Pi.single k 1)) l) j

end Rank41.Twv

#print axioms Rank41.Twv.Legal.add
#print axioms Rank41.Twv.Legal.smul
