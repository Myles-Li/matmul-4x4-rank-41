import NineRatio

/-! # Exclusion of the common plane and the forty-term formula -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


open Motion

theorem weight_difference (u v : localSpace r) (a : T) (c : ℂ)
    (e : weight r v a = c • weight r u a) : weight r (v - c • u) a = 0 := by
  rw [weight_eq,General.subtract,map_sub,map_smul,← weight_eq,← weight_eq,e,sub_self]

theorem General.impossible (g : General r s t) : False := by
  obtain ⟨u,v,_,h,l⟩ := g.pair
  have p : Comparison.Relation (weight r u) (weight r v) (tailVector r) :=
    fun e f i => g.cross g.reg e f i
  have n := Comparison.many (g.weights u) (g.weights v) g.at_most_six l
  have q (c : ℂ) (a : T) (e : weight r v a = c • weight r u a) : tailVector r a = 0 :=
    g.kernel (sub_ne_zero.mpr (h c)) (weight_difference _ _ _ _ e)
  obtain ⟨c,j⟩ := Comparison.ratio p l n g.tail_dim q
  exact g.visible (sub_ne_zero.mpr (h c)) (fun a m => weight_difference _ _ _ _ (j a m))

theorem no_forty (F : Square ℂ (Fin 40)) (h : Correct F) : False := by
  obtain ⟨_,_,_,g⟩ := general F h
  exact g.impossible

end Rank41.Nine

#print axioms Rank41.Nine.General.impossible
#print axioms Rank41.Nine.no_forty
