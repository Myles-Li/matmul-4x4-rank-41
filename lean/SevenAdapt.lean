import SevenNear

/-! # Moving a radial test inside the first slot -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv


variable {r : Radial 40}

def adapt (r : Radial 40) (a b : V) : V :=
  minor r.A r.N r.d r.e b • a - corr r.A r.N r.d r.e a b b

theorem adapt_mem (r : Radial 40) (a b : V) :
    vecMulVec (adapt r a b) b ∈ firstSlot r := by
  apply first_iff.mpr
  constructor
  · change evalCol r.A b _ = 0
    rw [adapt,map_sub,map_smul,smul_eq_mul,evalCol_apply,evalCol_apply,on_corr,minor_self]
    ring
  change evalCol r.N b _ = 0
  rw [adapt,map_sub,map_smul,smul_eq_mul,evalCol_apply,evalCol_apply,on_corr,minor_self]
  ring

theorem adapt_here {a : V} (h : vecMulVec a r.y ∈ firstSlot r) :
    adapt r a r.y = a := by
  rw [adapt,minor_one r.g.toFrame,corr,(first_iff.mp h).1,(first_iff.mp h).2,
    zero_smul,zero_smul,one_smul,add_zero,sub_zero]

theorem adapt_cont (r : Radial 40) (a : V) : Continuous (adapt r a) := by
  have c (L : R) (u : V) : Continuous (fun b : V => L (vecMulVec u b)) :=
    (evalRow L u).continuous_of_finiteDimensional
  unfold adapt corr adjD adjE
  fun_prop (disch := apply c)

end Rank41.Seven

#print axioms Rank41.Seven.adapt_cont
#print axioms Rank41.Seven.adapt_mem
