import PolesPhysical

/-! # The degree budget for twenty-one products and one more column -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn



variable {r : Radial 40}

abbrev Input (r : Radial 40) := (Pair ⊕ Unit) ⊕ (↥r.I)
abbrev Out := Fin 15 ⊕ Unit

def basisFor (X ι : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [Fintype ι] (h : finrank ℂ X = Fintype.card ι) : Basis ι ℂ X :=
  (finBasisOfFinrankEq ℂ X h).reindex (Fintype.equivFin ι).symm

def outBasis := basisFor Mat4 Out (by simp [dimM,Out])

def idle (r : Radial 40) (i : ↥r.I) : Words 40 := Pi.single i.val 1

theorem idle_syn (u : r.pairSpace) (i : ↥r.I) : syn r u (idle r i) = 0 := by
  have a : idle r i * word r u = 0 := by
    funext j
    rw [Pi.mul_apply]
    by_cases h : j = i.val
    · rw [h,word_at,send_apply,r.silent _ i.property,zero_mul,mul_zero]; rfl
    rw [idle,Pi.single_eq_of_ne h,zero_mul]
    rfl
  rw [syn_eq,a,map_zero]

theorem idle_free : LinearIndependent ℂ ((coordinateMap r.I) ∘ idle r) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have k := congrFun h i
  simp only [Finset.sum_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul] at k
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at k
  · change c i * (Pi.single i.val 1 : Words 40) i.val = 0 at k
    simpa using k
  intro j _ e
  change c j * (Pi.single j.val 1 : Words 40) i.val = 0
  rw [Pi.single_eq_of_ne (fun a => e (Subtype.ext a.symm)),mul_zero]

abbrev squareSpan (r : Radial 40) (b : V) := Submodule.span ℂ (Set.range (squares r b))

structure Extra (f : Family r) where
  x : ℂ → Words 40
  v : Words 40
  e : ℕ
  run : Runs x e v
  bound : e ≤ 4 * f.d + 4
  zero : ∀ t, syn r (f.u t) (x t) = 0
  extend : ∃ t, x t ∈ supportedOff r.I ∧ x t ∉ squareSpan r (f.a+t • f.b)

theorem input_card (two : r.I.card = 2) : finrank ℂ (Words 40) = Fintype.card (Input r ⊕ Out) := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_coe,two]
  simp [Words,Word,pair_card,Out]

end Rank41.Poles

#print axioms Rank41.Poles.outBasis
#print axioms Rank41.Poles.idle_free
#print axioms Rank41.Poles.input_card

