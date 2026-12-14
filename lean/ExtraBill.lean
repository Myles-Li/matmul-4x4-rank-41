import ExtraCover

/-! # A determinant inequality for the corrected family -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r}

namespace Arc
variable (f : Arc s)


include f in
theorem block_cap : s.block.card ≤ 5 :=
  (f.inf.five f.base f.nv f.trial.circuit f.trial.two).1

include f in
theorem at_least : 12 ≤ finrank ℂ s.Result := by
  have h := s.result_dim f.trial.circuit
  have d := f.block_cap
  omega

structure BasisCost (f : Arc s) (cost : ℕ) : Prop where
  witness : ∃ (ι : Type) (_ : Fintype ι) (p : ℂ → ι → Words 40)
    (v : ι → Words 40) (δ : ι → ℕ),
    Fintype.card ι = 23 + s.block.card ∧
    (∀ i, Runs (fun t => p t i) (δ i) (v i)) ∧
    (∀ t i, s.Z (f.u t) (p t i) = 0) ∧
    (∃ t, LinearIndependent ℂ (p t)) ∧ ∑ i, δ i ≤ cost

theorem bill (fp : Outside (flatWall r.F) r.y) (fq : Outside (fillWall r.F) r.y)
    (peak : Peak r f.b) {m x : ℕ} (pay : ∀ J ∈ f.due, f.Pays J m)
    (basis : BasisCost f x) : finrank ℂ s.Result * f.d ≤ f.due.card * m + x := by
  classical
  obtain ⟨ι,fi,p,v,δ,card,runs,zero,ind,cheap⟩ := basis.witness
  let d := finrank ℂ s.Result - 1
  have nd : finrank ℂ s.Result = d + 1 := by have := f.at_least; unfold d; omega
  have out : Fintype.card (Fin d ⊕ Unit) = finrank ℂ s.Result := by simp [nd]
  let z := basisFor s.Result (Fin d ⊕ Unit) out.symm
  obtain ⟨g,e,c,ne,all⟩ := f.cover nd z fp fq pay
  have count : finrank ℂ (Words 40) = Fintype.card (ι ⊕ (Fin d ⊕ Unit)) := by
    have w := s.result_dim f.trial.circuit
    rw [Fintype.card_sum,card,out,show finrank ℂ (Words 40) = 40 by simp [Words,Word]]
    omega
  have w := pole_bound (basisFor _ _ count) z f.Z_runs (f.full fp fq peak) c
    (nonzero_generic c ne).exists all runs zero ind
  rw [out] at w
  exact w.trans (Nat.add_le_add_left cheap _)

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.bill
