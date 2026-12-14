import TrioLoss

/-! # A second-label pivot survives in every set of twenty labels -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion Twv

variable {r s : Radial 40} {h k : V}


variable {l : V} {i j : Index}

def Live (r : Radial 40) (l : V) (i : Index) := ∃ v, reading r l i v ≠ 0

theorem exists_live (r : Radial 40) (n : l ≠ 0) (I : Finset Index) (b : 20 ≤ I.card) :
    ∃ i ∈ I, Live r l i := by
  obtain ⟨U,s,t⟩ := Finset.exists_subset_card_eq b
  have d : finrank ℂ (ann (ray l)) = 3 := by
    have e := ann_dim (ray l)
    rw [show finrank ℂ (ray l) = 1 from finrank_span_singleton n] at e
    exact Nat.add_left_cancel (n := 1) e
  have g := project_hyperplane r.correct (by simp) d U t
  rw [ann_ann] at g
  have eq : LinearMap.range (rowOuter l) = columnsIn (ray l) := by
    have f : Function.Injective (rowOuter l) := by
      apply (injective_iff_map_eq_zero _).mpr
      exact fun v e => (vecMulVec_eq_zero.mp e).resolve_left n
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨v,rfl⟩
      exact outer_columns (in_ray _) _
    rw [LinearMap.finrank_range_of_inj f,columns_dim,dimV,
      show finrank ℂ (ray l) = 1 from finrank_span_singleton n]
  by_contra k
  have z : Rank41.visible r.F (ray l) U = 0 := by
    apply LinearMap.ext
    intro M
    funext i
    obtain ⟨v,j⟩ := eq.ge M.property
    change r.F.right i.val M.val = 0
    rw [← j]
    exact by_contra fun t => k ⟨_,s i.property,v,t⟩
  rw [z,rk,LinearMap.range_zero,finrank_bot] at g
  contradiction

theorem Live.unit (p : Live r l i) : ∃ v, reading r l i v = 1 := by
  obtain ⟨v,n⟩ := p
  exact ⟨(reading r l i v)⁻¹ • v,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ n]⟩

theorem Live.pivot (p : Live r l i) : Pivots r l {i} := by
  intro j m
  rw [Finset.mem_singleton] at m
  subst j
  obtain ⟨v,n⟩ := p.unit
  exact ⟨v,n,fun _ b t => (t (Finset.mem_singleton.mp b)).elim⟩

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.exists_live
#print axioms Rank41.Radial.Quint.Live.pivot
