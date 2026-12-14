import NineSix

/-! # The two transverse evaluations on a pencil -/

noncomputable section
namespace Rank41.Nine
open Module Matrix Rank41.Incidence Rank41.Radial
open Restriction Pencil Twv
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40} {t : Twv.Frame r}


variable {Y S : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]

structure Slides (L D E : Y →ₗ[ℂ] S) (W : Submodule ℂ S) : Prop where
  two : finrank ℂ (LinearMap.ker L) = 2
  three : finrank ℂ W = 3
  reach : ∀ x, D x ∈ LinearMap.range L ∧ E x ∈ LinearMap.range L
  compat : ∀ x u v, L u = D x → L v = E x → E u - D v ∈ W
  free : ∀ x, L x = 0 → x ≠ 0 → ∀ a b : ℂ, a • D x + b • E x = 0 → a = 0 ∧ b = 0
  generate : ∀ U : Submodule ℂ Y, LinearMap.ker L ≤ U →
    (∀ x ∈ U, D x ∈ U.map L ∧ E x ∈ U.map L) → W ≤ U.map L → U = ⊤

namespace Slides
variable {L D E : Y →ₗ[ℂ] S} {W : Submodule ℂ S} (h : Slides L D E W)
include h

omit [FiniteDimensional ℂ Y] [FiniteDimensional ℂ S] in
theorem rotate {x y : Y} (a : L x = 0) (b : L y = 0) : E x - D y ∈ W :=
  h.compat 0 x y (by rw [a,map_zero]) (by rw [b,map_zero])

def delta (L D E : Y →ₗ[ℂ] S) : LinearMap.ker L × LinearMap.ker L →ₗ[ℂ] S :=
  (E.domRestrict (LinearMap.ker L)).comp (LinearMap.fst ℂ _ _) -
    (D.domRestrict (LinearMap.ker L)).comp (LinearMap.snd ℂ _ _)

theorem delta_eq : LinearMap.range (delta L D E) = W := by
  let R := LinearMap.range (delta L D E)
  have a : R ≤ W := by
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact h.rotate x.property y.property
  apply Submodule.eq_of_le_of_finrank_le a
  by_contra! b
  have l : finrank ℂ R ≤ finrank ℂ (LinearMap.ker L) := by
    rw [h.three] at b
    rw [h.two]
    exact Nat.le_of_lt_succ b
  let P := (D.domRestrict (LinearMap.ker L)).codRestrict R fun x =>
    ⟨(0,-x),by change E 0 - D (-x.val) = D x.val;rw [map_zero,map_neg,sub_neg_eq_add,zero_add]⟩
  let Q := (E.domRestrict (LinearMap.ker L)).codRestrict R fun x =>
    ⟨(x,0),by change E x.val - D 0 = E x.val;rw [map_zero,sub_zero]⟩
  have k (x : LinearMap.ker L) (n : x ≠ 0) (c : ℂ) (e : Q x = c • P x) : False := by
    have u : E x.val = c • D x.val := congrArg Subtype.val e
    exact one_ne_zero (h.free x x.property (fun w => n (Subtype.ext w)) (-c) 1
      (by rw [u,one_smul,← add_smul,neg_add_cancel,zero_smul])).2
  rcases singular_member P Q (by rw [h.two];decide) l with ⟨x,n,j⟩|⟨c,x,n,j⟩
  · exact one_ne_zero (h.free x x.property (fun w => n (Subtype.ext w)) 1 0
      (by rw [one_smul,zero_smul,add_zero];exact congrArg Subtype.val j)).1
  exact k x n c j

theorem generator : ∃ a b, L a = 0 ∧ L b = 0 ∧ E a = D b ∧ a ≠ 0 ∧
    b ∉ Submodule.span ℂ {a} := by
  have d := (delta L D E).finrank_range_add_finrank_ker
  rw [h.delta_eq,h.three,finrank_prod,h.two] at d
  obtain ⟨⟨a,b⟩,j,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show LinearMap.ker (delta L D E) ≠ ⊥ by intro e;rw [e,finrank_bot] at d;contradiction)
  have e : E a.val = D b.val := sub_eq_zero.mp (show E a.val - D b.val = 0 from j)
  have na : a.val ≠ 0 := by
    intro z
    have nb : b.val ≠ 0 := fun w => n (Prod.ext (Subtype.ext z) (Subtype.ext w))
    exact one_ne_zero (h.free b b.property nb 1 0
      (by rw [one_smul,zero_smul,add_zero,← e,z,map_zero])).1
  refine ⟨a,b,a.property,b.property,e,na,?_⟩
  rintro g
  obtain ⟨c,f⟩ := Submodule.mem_span_singleton.mp g
  exact one_ne_zero (h.free a a.property na (-c) 1 (by
    rw [e,← f,map_smul,one_smul,← add_smul,neg_add_cancel,zero_smul])).2

end Slides

end Rank41.Nine

#print axioms Rank41.Nine.Slides.delta_eq
#print axioms Rank41.Nine.Slides.generator
