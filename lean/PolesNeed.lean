import PolesCost

/-! # The minimum total degree of the pole factors -/

noncomputable section
namespace Rank41.Poles
open Module Matrix Rank41.Incidence Radial Motion Extn
variable {r : Radial 40}


namespace Extra
variable {f : Family r} (x : Extra f)

def columns (t : ℂ) : Input r → Words 40 :=
  Sum.elim (Sum.elim (squares r (f.a+t • f.b)) (fun _ : Unit => x.x t)) (idle r)

def degrees : Input r → ℕ :=
  Sum.elim (Sum.elim (fun q : Pair => wt q.val.1 + wt q.val.2) (fun _ : Unit => x.e))
    (fun _ : ↥r.I => 0)

def lead : Input r → Words 40 :=
  Sum.elim (Sum.elim (squares r f.b) (fun _ : Unit => x.v)) (idle r)

theorem runs (i : Input r) : Runs (fun t => x.columns t i) (x.degrees i) (x.lead i) := by
  rcases i with (i|j)|k
  · exact f.squares_runs i
  · exact x.run
  · exact .const _

theorem kernel (t : ℂ) (i : Input r) : syn r (f.u t) (x.columns t i) = 0 := by
  rcases i with (i|j)|k
  · exact (f.finite t).squares_syn i
  · exact x.zero t
  · exact idle_syn _ _

theorem exists_independent : ∃ t, LinearIndependent ℂ (x.columns t) := by
  obtain ⟨t,h,m⟩ := x.extend
  have j := append_one (U := squareSpan r (f.a + t • f.b)) (f.squares t) (fun i => Submodule.subset_span ⟨i,rfl⟩) m
  refine ⟨t,joined_independent j ?_ idle_free⟩
  rintro (k|u)
  · exact squares_off _ _
  · exact h

include x in
theorem lower (two : r.I.card = 2) (full : Function.Surjective (syn r f.v))
    {g : ℂ → ℂ} {m : ℕ} {e : ℂ} (c : Runs g m e) (ne : ∃ t, g t ≠ 0)
    (cover : ∀ a, CoversAt outBasis (fun t => syn r (f.u t)) g a) :
    12 * f.d ≤ m + 32 := by
  let b : Basis (Input r ⊕ Out) ℂ (Words 40) := basisFor _ _ (input_card two)
  have k := pole_bound b outBasis f.syn_runs full c ne cover x.runs x.kernel x.exists_independent
  have a : Fintype.card Out = 16 := by simp [Out]
  have s : ∑ i : Input r, x.degrees i = 28 + x.e := by
    simp only [Input,degrees,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      wt_sum,Fintype.sum_unique,Finset.sum_const_zero,add_zero]
  rw [a,s] at k
  have l := x.bound
  omega

end Extra

end Rank41.Poles

#print axioms Rank41.Poles.Extra.lower

