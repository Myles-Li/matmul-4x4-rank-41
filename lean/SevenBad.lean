import SevenRich

/-! # A finite collection of exceptional subspaces -/

noncomputable section
namespace Rank41.Seven
open Module Matrix Rank41.Incidence Rank41.Radial
open Pencil Restriction Twv

variable {C : Submodule ℂ (End ℂ V)} {y : V}

variable {r : Radial 40} {m : Model C y}

def Blind (r : Radial 40) (I : Set (Fin 40)) :=
  ∃ M : firstSlot r, M.val ≠ 0 ∧ ∀ i ∈ I, r.F.left i M.val = 0

abbrev Bad (r : Radial 40) := {I // Blind r I}

namespace Bad
variable (I : Bad r)

def test : firstSlot r := I.property.choose

def space : Submodule ℂ V := LinearMap.ker I.test.val.mulVecLin

theorem proper : I.space ≠ ⊤ := by
  intro k
  apply I.property.choose_spec.1
  change I.test.val = 0
  apply Matrix.mulVec_injective
  funext v
  rw [zero_mulVec]
  exact k.ge Submodule.mem_top

end Bad

namespace Presentation
variable (p : Presentation r m)

theorem test_exists {x : X} (a : ¬ p.Free x) :
    ∃ I : Bad r, Twv.diag r.F I.test.val (p.u x) = 0 := by
  unfold Free at a
  push Not at a
  obtain ⟨M,h,n⟩ := a
  let K : Set (Fin 40) := {i | p.u x i ≠ 0}
  have q : Blind r K := by
    refine ⟨M,n,?_⟩
    intro i e
    have v : r.F.left i M.val * p.u x i = 0 := congrFun h i
    exact (mul_eq_zero.mp v).resolve_right e
  let I : Bad r := ⟨K,q⟩
  refine ⟨I,?_⟩
  funext i
  change r.F.left i I.test.val * p.u x i = 0
  by_cases e : p.u x i = 0
  · rw [e,mul_zero]
  rw [show r.F.left i I.test.val = 0 from I.property.choose_spec.2 i e,zero_mul]

theorem product_zero {x : X} {M : firstSlot r} (a : Twv.diag r.F M.val (p.u x) = 0)
    {N : firstSlot r} (b : ∀ c, N.val *ᵥ m.p x c = 0) :
    M.val * p.block (m.p x) N.val = 0 := by
  have j : Twv.diag r.F N.val (p.u x) = Slc.record r.F r.i r.j (p.block (m.p x) N.val) :=
    p.simple b
  have h : OpenSlot r.F r.i r.j M.val := first_iff.mp M.property
  rw [← recover _ r.correct,← Slc.diag_record h,← j,Slc.commute,a,map_zero,map_zero]

end Presentation

end Rank41.Seven

#print axioms Rank41.Seven.Bad.proper
#print axioms Rank41.Seven.Presentation.product_zero
