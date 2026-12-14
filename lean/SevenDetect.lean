import SevenBad

/-! # Radial detection forces faithful readings -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y}

namespace Presentation
variable (p : Presentation r m)

def detects (b : V) :=
  ∀ c : V, b ⬝ᵥ c = 0 →
    (∀ a : V, vecMulVec a b ∈ firstSlot r → decodeRow r.F (vecMulVec a b) (p.s c) = 0) → c = 0

theorem covers {x : X} {b : V} (e : p.detects b) (k : m.p x b = 0)
    (I : Bad r) (a : Twv.diag r.F I.test.val (p.u x) = 0) :
    LinearMap.range (m.p x) ≤ I.space := by
  have h (v : V) : m.p x (vecMul v I.test.val) = 0 := by
    apply e
    · rw [m.sym,k,dotProduct_zero]
    intro z l
    rw [← p.block_row,vecMul_vecMul]
    have u : ∀ c, (vecMulVec z b) *ᵥ m.p x c = 0 := by
      intro c
      rw [outer_apply,m.sym,k,dotProduct_zero,zero_smul]
    rw [p.product_zero (M := I.test) a (N := ⟨_,l⟩) u,vecMul_zero]
  rintro _ ⟨c,rfl⟩
  change I.test.val *ᵥ m.p x c = 0
  apply dot_tests
  intro v
  rw [dotProduct_mulVec,m.sym,h,dotProduct_zero]

theorem free_of_detects {b : V} {x : X} (e : p.detects b) (k : m.p x b = 0)
    (l : ∀ I : Bad r, ¬ LinearMap.range (m.p x) ≤ I.space) : p.Free x := by
  by_contra u
  obtain ⟨I,h⟩ := p.test_exists u
  exact l I (p.covers e k I h)

end Presentation

end Rank41.Seven

#print axioms Rank41.Seven.Presentation.free_of_detects
