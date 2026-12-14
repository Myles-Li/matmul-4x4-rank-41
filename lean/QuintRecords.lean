import QuintComplete

/-! # The eight-dimensional space of active second readings -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


def record (r : Radial 40) := (r.scale r.X).comp (rightData r)

abbrev records (r : Radial 40) := (Block r).map (record r)

theorem record_on (B : Mat4) {i} (n : i ∉ r.I) :
    record r B i = r.F.right i B := by
  rw [record,LinearMap.comp_apply,scale_apply,div_self (r.active_nonzero i n),one_mul]
  rfl

theorem record_off (r : Radial 40) (B : Mat4) : record r B ∈ supportedOff r.I := by
  apply (Rank41.off_iff _ _).mpr
  intro i h
  rw [record,LinearMap.comp_apply,scale_apply,r.silent _ h,div_zero,zero_mul]

theorem record_inj (r : Radial 40) : Function.Injective (record r) := by
  intro B M h
  apply r.xinj
  funext i
  rw [send_apply,send_apply]
  by_cases n : i ∈ r.I
  · rw [r.silent _ n,zero_mul,zero_mul]
  rw [← record_on _ n,← record_on M n,h]

theorem record_shift (r : Radial 40) (B : Mat4) :
    r.scale r.P (record r B) = r.scale r.P (rightData r B) := by
  funext i
  rw [scale_apply,scale_apply]
  by_cases n : i ∈ r.I
  · rw [r.silent _ n,div_zero,zero_mul,zero_mul]
  rw [record_on _ n]
  rfl

theorem contains : records r ≤ relations r := by
  rintro _ ⟨B,m,rfl⟩
  refine ⟨(0,⟨-B,(Block r).neg_mem m⟩),?_⟩
  change r.scale r.P (rightData r 0) - record r (-B) = _
  rw [map_zero,map_zero,map_neg,zero_sub,neg_neg]

theorem shifted : (records r).map (r.scale r.P) ≤ relations r := by
  rintro _ ⟨_,⟨B,m,rfl⟩,rfl⟩
  refine ⟨(⟨B,m⟩,0),?_⟩
  change r.scale r.P (rightData r B) - record r 0 = _
  rw [record_shift,map_zero,sub_zero]

theorem Case.record_dim (a : Case r s) : finrank ℂ (records r) = 8 := by
  unfold records
  have j : Function.Injective ((record r).domRestrict (Block r)) :=
    fun _ _ e => Subtype.ext (record_inj r e)
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj j,block_size,a.counts.1]

abbrev residual (r : Radial 40) (C : Mat4) := orth r (LinearMap.range (weighted r C))

theorem Case.in_residual (a : Case r s) {C : Mat4} (m : C ∈ r.firstPanel) :
    records r ≤ residual r C := by
  rintro _ ⟨B,b,rfl⟩
  refine orth_iff.mpr ⟨record_off _ _,?_⟩
  rintro _ ⟨x,rfl⟩
  rw [dotProduct_comm,record,LinearMap.comp_apply,(orthogonal a.front.cov m _ _).2]
  exact a.perpendicular m x b

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.Case.record_dim
#print axioms Rank41.Radial.Quint.Case.in_residual
#print axioms Rank41.Radial.Quint.shifted
