import TwvPlainData

/-! # Linear representatives of the uncorrected tensors -/

noncomputable section
namespace Rank41.Twv
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction CoefficientRankSum RectangularCompletion

variable {r : Radial 40} {D : Submodule ℂ V}

namespace Frame
variable (t : Frame r)

def representing : Submodule ℂ (t.blank × Words 40) where
  carrier := {u | Carries r.F r.i r.j u.1.val u.2}
  zero_mem' := by
    obtain ⟨v,hv⟩ := (t.compatible_blank 0).2.2
    simpa using hv.smul 0
  add_mem' := fun {u v} a b => Carries.add a b
  smul_mem' := fun c _ a => Carries.smul a c

theorem representation :
    ∃ w : t.blank →ₗ[ℂ] Words 40, ∀ T : t.blank, Carries r.F r.i r.j T.val (w T) := by
  let : AddCommGroup t.blank := Module.addCommMonoidToAddCommGroup ℂ
  let a := (LinearMap.fst ℂ t.blank (Words 40)).domRestrict t.representing
  have sur : Function.Surjective a := by
    intro T
    obtain ⟨v,h⟩ := (t.compatible_blank T).2.2
    exact ⟨⟨(T,v),h⟩,rfl⟩
  obtain ⟨b,hb⟩ := a.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  refine ⟨(LinearMap.snd ℂ t.blank (Words 40)).comp (t.representing.subtype.comp b),?_⟩
  intro T
  have g : (b T).val.1 = T := LinearMap.congr_fun hb T
  have v : Carries r.F r.i r.j (b T).val.1.val (b T).val.2 := (b T).property
  rw [g] at v
  exact v

end Frame

end Rank41.Twv

#print axioms Rank41.Twv.Frame.representation
