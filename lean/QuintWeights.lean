import QuintRecords

/-! # Changing from a total test to a single-group test -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


def rescale (r : Radial 40) (C D : Mat4) :=
  (filterWord (fun i => weight r D i / weight r C i)).comp ((record r).domRestrict (Block r))

variable {C D : Mat4}

theorem rescale_eq (B : Block r) (i : Fin 40) :
    rescale r C D B i = weight r D i / weight r C i * record r B.val i := rfl

theorem rescale_loc (r : Radial 40) (C D : Mat4) :
    Located (LinearMap.range (rescale r C D)) (footprint r D) := by
  rintro _ ⟨x,rfl⟩ i h
  rw [rescale_eq]
  by_cases n : i ∈ r.I
  · rw [(Rank41.off_iff _ _).mp (record_off r _) i n,mul_zero]
  rw [show weight r D i = 0 from by_contra (fun z => h (belongs.mpr ⟨n,z⟩)),zero_div,zero_mul]

theorem rescale_rank (t : Total r C) (d : D ∈ r.firstPanel) :
    rk ((coordinateMap (footprint r D)).comp ((rightData r).domRestrict (Block r))) ≤
      rk (rescale r C D) := by
  apply rk_mono
  intro B h
  funext i
  obtain ⟨n,v⟩ := belongs.mp i.property
  have z : rescale r C D B i.val = 0 := congrFun h _
  rw [rescale_eq,record_on _ n] at z
  exact (mul_eq_zero.mp z).resolve_left (div_ne_zero v (fun e => v (t _ n e _ d)))

theorem Case.rescale_le (a : Case r s) (t : Total r C) (d : D ∈ r.firstPanel) :
    LinearMap.range (rescale r C D) ≤ residual r C := by
  rintro _ ⟨B,rfl⟩
  apply orth_iff.mpr
  refine ⟨(Rank41.off_iff _ _).mpr (fun i m => rescale_loc r C D _ ⟨B,rfl⟩ _ (fun e =>
    (belongs.mp e).1 m)),?_⟩
  rintro _ ⟨x,rfl⟩
  apply Eq.trans _ (a.perpendicular d x B.property)
  apply Finset.sum_congr rfl
  intro i _
  rw [rescale_eq,weighted_eq,weighted_eq]
  by_cases n : i ∈ r.I
  · rw [(Rank41.off_iff _ _).mp (shifted_off a.front.cov x) i n,mul_zero,mul_zero,
      mul_zero,zero_mul]
  rw [record_on _ n]
  by_cases z : weight r C i = 0
  · rw [t i n z D d,zero_div,zero_mul,zero_mul,zero_mul,zero_mul]
  change _ = _ * r.F.right i B.val
  field_simp

theorem Parallel.piece {μ : ℂ} {v : V} (a : Parallel r s μ v)
    (t : Total r C) {c : ℂ} (n : c ≠ μ) {u : V} (nu : u ≠ 0)
    (m : vecMulVec u v ∈ r.nodes c) :
    ∃ E ≤ residual r C, Located E (r.cohort c) ∧ 2 ≤ finrank ℂ E := by
  have k := (a.four nu a.nv m).trans (oneSide_loc a.front.cov _).size
  have p := a.additional k (Finset.disjoint_of_subset_left (within m) (disjoint r n))
  exact ⟨_,a.rescale_le t (r.node_first m),(rescale_loc _ _ _).widen (within m),
    p.trans (rescale_rank t (r.node_first m))⟩

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.rescale_le
#print axioms Rank41.Radial.Quint.Parallel.piece
