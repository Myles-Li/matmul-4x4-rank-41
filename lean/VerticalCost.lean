import VerticalInvisible

/-! # At most six pure-label classes modulo physical inputs -/

noncomputable section
namespace Rank41.Ten
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv

variable {r : Radial 40} {t : Twv.Frame r} {d : Chart t}
open CoefficientRankSum RectangularCompletion


namespace Vertical
variable (v : Vertical d)

def hidden := isolated r.F (ann (perp v.z)) v.flatᶜ

theorem flat_card : v.flat.card ≤ 8 + finrank ℂ v.hidden := by
  have l : v.input ≤ firstZero r.F v.flat :=
    fun M a i h => (v.flat_iff _).mp h _ a
  have k := transpose_in (F := r.F) l
    (show v.input ≤ LinearMap.ker (atCol v.z) from inf_le_right)
  obtain ⟨a,G,e,c,_⟩ := Restriction.crop (transpose_correct r.correct) (perp v.z) v.flat
  have w := ten_cost c (perp_dim v.nz) (iso_le _ _ _)
    ((show 10 ≤ finrank ℂ (v.input.map trMat) by
      rw [tr_dimension,v.input_dim]).trans (Submodule.finrank_mono k))
  rw [double_flip] at e
  rw [Fintype.card_fin] at w
  have d := ann_dim (perp v.z)
  rw [perp_dim v.nz] at d
  have y := isolated_dim r.F (ann (perp v.z)) v.flatᶜ
  have q := v.flat.card_compl_add_card
  rw [Fintype.card_fin] at q
  unfold hidden
  omega

theorem six_classes : finrank ℂ (classes r v.flat) ≤ 6 := by
  have l : v.hidden ≤ freeInputs r.F v.flatᶜ := fun M h => ((isolated_iff _ _ _ M).mp h).2
  have f := Submodule.finrank_mono l
  have b := Submodule.finrank_mono (physically_supported (s := v.flat) d.two)
  rw [mono_dim _ (Slc.record_inj r)] at b
  have c := Twv.balance (native r v.flat) (Slc.project r.F r.i r.j)
  exact (show ∀ a b c d e : ℕ, a≤8+b → b≤c → d+c=e → e+2=a → d≤6 by
    intros;omega) _ _ _ _ _ v.flat_card (f.trans b) c (native_dim v.anchors d.two)

end Vertical

end Rank41.Ten

#print axioms Rank41.Ten.Vertical.flat_card
#print axioms Rank41.Ten.Vertical.six_classes
