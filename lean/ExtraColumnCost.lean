import ExtraCofactor

/-! # The cost of the last column is controlled by four independent rows -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


namespace Arc
variable (f : Arc s)

theorem correct_column (k : Fin 4 → Pick) {a : ℂ} {x : Words 40}
    (h : s.Z (f.u a) x = 0) :
    ∃ (W : ℂ → Words 40) (v : Words 40), Runs W (∑ i, f.weight (k i)) v ∧
      W a = (f.layout k a).det • x ∧ ∀ t, s.Z (f.u t) (W t) = 0 := by
  obtain ⟨Q,q⟩ := f.matrix_run k
  obtain ⟨M,D,m,z,e⟩ := f.section_run h
  let δ := fun i => f.weight (k i)
  let P := f.layout k
  have work (j : Fin 4) : ∃ w : ℂ → Words 40, ∃ u, Runs w (∑ i, δ i) u ∧ w a = 0 ∧
      ∀ t, s.Z (f.u t) (w t) =
        s.effects.mkQ (vecMulVec (cofactor (P t) (M t) j) ((P t).col j)) := by
    have d := minor_runs (P := P) (δ := δ) q m j
    have c := replacement_eq f.d δ j
    rw [← c.2]
    exact f.row_lift a (k j) d (by rw [z,cofactor_zero]) c.1
  choose w u hw ha hs using work
  have b := run_sum Finset.univ (fun i _ => hw i)
  have r := (run_det (M := P) (d := δ) q).map
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight x)
  refine ⟨_,_,r.add (b.map (-(LinearMap.id : Words 40 →ₗ[ℂ] Words 40))),?_,?_⟩
  · simp [ha,P]
  intro t
  change s.Z (f.u t) ((P t).det • x + -(∑ j, w j t)) = 0
  rw [map_add,map_neg,map_sum,map_smul]
  simp_rw [hs]
  rw [← map_sum,cofactor_total,map_smul,e,add_neg_cancel]

theorem cost_of_layout (o : Omit s f.b) {k : Fin 4 → Pick} {a : ℂ}
    (h : (f.layout k a).det ≠ 0) : f.BasisCost (26 + ∑ i, f.weight (k i)) := by
  obtain ⟨Q,q⟩ := f.matrix_run k
  have d := (run_det (M := f.layout k) (d := f.weight ∘ k) q).curve.generic_ne h
  obtain ⟨t,n,i⟩ := (d.and (f.general_kept o)).exists
  obtain ⟨x,z,m⟩ := f.spare o t
  obtain ⟨w,u,b,e,c⟩ := f.correct_column k z
  apply f.extend_twenty o b c i
  rw [e,map_smul,Submodule.smul_mem_iff _ n]
  exact m

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.correct_column
#print axioms Rank41.Extra.Arc.cost_of_layout
