import FinitePencil
import EligiblePencil

/-! # Choosing two high-rank generators of the same pencil -/

noncomputable section
namespace Rank41.Pencil
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


def Same (A N B M : LabelRead) : Prop :=
  ∀ X, (A X = 0 ∧ N X = 0) ↔ (B X = 0 ∧ M X = 0)

structure Nice (A N : LabelRead) : Prop where
  high : 3 ≤ (entries A).rank
  diff : ∀ c : ℂ, 2 ≤ (entries N - c • entries A).rank

variable {A N U W : LabelRead}

theorem nice_first (p : Eligible (entries U) (entries W)) :
    ∃ A N, Nice A N ∧ Same A N U W := by
  rcases p.high with h | h
  · exact ⟨U,W,⟨h,p.diff⟩,fun _ => Iff.rfl⟩
  refine ⟨U+W,U,⟨by rw [map_add]; exact h,?_⟩,?_⟩
  · intro c
    by_cases nc : c = 0
    · simpa [nc] using p.first
    have eq : entries U - c • entries (U+W) =
        -c • (entries W - ((1 - c) / c) • entries U) := by
      rw [map_add,smul_sub,smul_smul,neg_mul,mul_div_cancel₀ _ nc]
      module
    rw [eq,matrix_rank_smul (neg_ne_zero.mpr nc)]
    exact p.diff _
  · intro X
    simp only [LinearMap.add_apply]
    constructor
    · rintro ⟨h,t⟩
      exact ⟨t,by simpa [t] using h⟩
    · rintro ⟨a,b⟩
      exact ⟨by rw [a,b,zero_add],a⟩

theorem nice_pair (p : Eligible (entries U) (entries W)) :
    ∃ A N, Nice A N ∧ 3 ≤ (entries N).rank ∧ Same A N U W := by
  obtain ⟨A,N,h,s⟩ := nice_first p
  obtain ⟨c,hc⟩ := another_high h.high (entries N)
  refine ⟨A,N - c • A,⟨h.high,?_⟩,by rw [map_sub,map_smul]; exact hc,?_⟩
  · intro d
    rw [map_sub,map_smul,sub_sub,← add_smul]
    exact h.diff _
  intro X
  rw [← s X,LinearMap.sub_apply,LinearMap.smul_apply]
  constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,by simpa [a] using b⟩

theorem Nice.non_scalar (p : Nice A N) (c : ℂ) :
    ¬ ∀ y, (entries N).mulVecLin y = c • (entries A).mulVecLin y := by
  intro t
  have e : entries N = c • entries A := by
    apply Matrix.mulVec_injective
    funext y
    rw [smul_mulVec]
    exact t y
  have z := p.diff c
  simp [e] at z

end Rank41.Pencil

#print axioms Rank41.Pencil.nice_pair
#print axioms Rank41.Pencil.Nice.non_scalar
