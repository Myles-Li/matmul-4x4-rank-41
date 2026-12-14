import QuintUnit

/-! # Exclusion of proportional rows in the five-dimensional case -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv

namespace Parallel
variable {μ : ℂ} {v : V} (a : Parallel r s μ v)
include a


theorem outside : Located (records r) (r.cohort μ)ᶜ := by
  rintro _ ⟨B,m,rfl⟩ i h
  have t : i ∈ r.cohort μ := by simpa using h
  rw [record_on _ (r.cohort_mem.mp t).1]
  exact a.eight.2 _ m _ t

theorem impossible (o : Outside (outputWalls r.F) r.y) (p : Outside (tripleWalls r.F) r.y) :
    False := by
  let q := (LinearMap.pi fun i => pairing (r.F.output i)).domRestrict r.firstPanel
  obtain ⟨C,z⟩ := max_coordinate q
  have t : Total r C.val := fun i _ h M m => z i h ⟨M,m⟩
  obtain ⟨f,h,y⟩ := a.triple o
  have pieces (i) : ∃ D ≤ residual r C.val, Located D (r.cohort (f i)) ∧ 2 ≤ finrank ℂ D := by
    obtain ⟨j,u,n,m⟩ := y i
    exact a.piece t j n m
  obtain ⟨D,d,l,w,b⟩ := accumulate h pieces
  obtain ⟨E,e,m,u⟩ := a.special C.val
  obtain ⟨k,g⟩ := overlap p h l w
  have j : Located (records r ⊔ D) (r.cohort μ)ᶜ := by
    apply (a.outside.add l).widen
    exact Finset.union_subset (Finset.Subset.refl _) (fun i n =>
      Finset.mem_compl.mpr (Finset.disjoint_left.mp (away (fun i => (y i).1)) n))
  have inc : (records r ⊔ D) ⊔ E ≤ residual r C.val :=
    sup_le (sup_le (a.in_residual C.property) d) e
  have cost := Submodule.finrank_mono inc
  have add := j.sum m (Finset.disjoint_left.mpr fun _ n => Finset.mem_compl.mp n)
  rw [add] at cost
  have balance := Submodule.finrank_sup_add_finrank_inf_eq (records r) D
  rw [a.record_dim] at balance
  obtain ⟨eq,lo,hi⟩ := saturation b k balance u cost (a.lower t a.seven) (a.residual_dim C.val)
  have full := Submodule.eq_of_le_of_finrank_le inc (lo.trans add.ge)
  have not_all : ¬ SeesAll r C.val := fun f =>
    (by decide : ¬27 ≤ 26) ((a.higher t a.seven f).trans hi)
  unfold SeesAll at not_all
  push Not at not_all
  obtain ⟨i,n,v⟩ := not_all
  have no : i ∉ r.cohort μ := fun i => a.complete t i v
  exact a.forbidden o n ((sup_le contains (g eq)) (j.recover m no (full.ge (missing n v))))

end Parallel

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Parallel.impossible
