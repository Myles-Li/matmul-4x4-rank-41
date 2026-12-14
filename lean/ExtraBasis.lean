import ExtraTriple

/-! # Completing projected kernel vectors with constant columns -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


theorem leading_free {X ι : Type} [AddCommGroup X] [Module ℂ X] [Fintype ι]
    {p : ℂ → ι → X} {v : ι → X} {d : ι → ℕ}
    (r : ∀ i, Runs (fun t => p t i) (d i) (v i)) (h : LinearIndependent ℂ v) :
    ∃ t, LinearIndependent ℂ (p t) := by
  classical
  obtain ⟨f,hf⟩ := coordinates h
  let M (t : ℂ) : Matrix ι ι ℂ := Matrix.of (fun i j => f i (p t j))
  let N : Matrix ι ι ℂ := Matrix.of (fun i j => f i (v j))
  have m : N = 1 := by
    ext i j
    exact (hf i j).trans Matrix.one_apply.symm
  have c := run_det (M := M) (N := N) (d := d) (fun i j => (r j).map (f i))
  obtain ⟨t,ht⟩ := (nonzero_generic c (by rw [m,det_one]; exact one_ne_zero)).exists
  exact ⟨t,LinearIndependent.of_comp (LinearMap.pi f) (Matrix.linearIndependent_cols_of_det_ne_zero ht)⟩

namespace Split
variable (s)

abbrev rest := r.I ∪ s.block
def stop (i : ↥s.rest) : Words 40 := Pi.single i.val 1

theorem stop_zero (i : ↥s.rest) (B : r.pairSpace) : s.Z B (s.stop i) = 0 := by
  rcases Finset.mem_union.mp i.property with a|a
  · change s.effects.mkQ (syn r B (idle r ⟨i,a⟩)) = 0
    rw [idle_syn,map_zero]
  apply s.ignore
  exact (off_iff _ _).mpr fun j hj => Pi.single_eq_of_ne
    (by rintro rfl; exact Finset.mem_compl.mp hj a) _

theorem stop_free : LinearIndependent ℂ s.stop := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have k := congrFun h i.val
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at k
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at k
  · simpa [stop] using k
  intro j _ e
  rw [stop,Pi.single_eq_of_ne (fun a => e (Subtype.ext a.symm)),mul_zero]

theorem off_stop (i : ↥s.rest) : coordinateMap s.restᶜ (s.stop i) = 0 := by
  funext j
  change (Pi.single i.val 1 : Words 40) j.val = 0
  rw [Pi.single_eq_of_ne (fun h : j.val = i.val =>
    Finset.mem_compl.mp j.property (h.symm ▸ i.property))]

end Split

namespace Arc
variable (f : Arc s)

theorem cheap {ι : Type} [Fintype ι] (card : Fintype.card ι = 21)
    {p : ℂ → ι → Words 40} {v : ι → Words 40} {d : ι → ℕ}
    (q : ∀ i, Runs (fun t => p t i) (d i) (v i))
    (z : ∀ t i, s.Z (f.u t) (p t i) = 0)
    (e : ∃ t, LinearIndependent ℂ (coordinateMap s.restᶜ ∘ p t)) :
    f.BasisCost (∑ i, d i) := by
  obtain ⟨t,h⟩ := e
  refine ⟨⟨(↥s.rest ⊕ ι),inferInstance,fun t => Sum.elim s.stop (p t),Sum.elim s.stop v,
    Sum.elim (fun _ => 0) d,?_,?_,?_,⟨t,joined_independent s.stop_free s.off_stop h⟩,?_⟩⟩
  · rw [Fintype.card_sum,Fintype.card_coe,Split.rest,Finset.card_union_of_disjoint s.active_block,
      f.trial.two,card]
    omega
  · exact joined_runs (p := fun _ => s.stop) (fun i => Runs.const _) q
  · rintro t (i|j)
    · exact s.stop_zero _ _
    exact z _ _
  simp [Fintype.sum_sum_type]

end Arc

end Rank41.Extra

#print axioms Rank41.Extra.Arc.cheap
