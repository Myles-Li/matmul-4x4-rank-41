import ExtraRemaining

/-! # One output entry controls the five exceptional first readings -/

noncomputable section
namespace Rank41.Extra
open Module Matrix Rank41.Incidence

open Radial Motion Extn Pencil Restriction Filter

open Poles
variable {r : Radial 40} {s : Split r} {b : V} {B : r.pairSpace} {J : Finset (Fin 40)}


structure Face (s : Split r) where
  c : V
  v : V
  nc : c ≠ 0
  nv : v ≠ 0
  cut : ∀ M ∈ s.remaining, c ⬝ᵥ M *ᵥ v = 0

theorem Split.face (t : Trial r s) (d : finrank ℂ s.remaining = 15) :
    Nonempty (Face s) := by
  have a := orthMat_dim s.remaining
  obtain ⟨C,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show orthMat s.remaining ≠ ⊥ by intro e; rw [e,finrank_bot,d] at a; contradiction)
  let L := untouched r s.rest
  have l : 3 ≤ finrank ℂ (carrier L) := by
    have v := (s.large_dark t).trans ((Submodule.finrank_mono
      (all_columns L)).trans (columns_dim _).le)
    exact (show ∀ x : ℕ, 10 ≤ 4*x → 3 ≤ x by intros; omega) _ v
  have sub : cols C ≤ ann (carrier L) := by
    rintro _ ⟨y,rfl⟩
    have k : carrier L ≤ LinearMap.ker (dotLeft (C *ᵥ y)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨M,h,x,rfl⟩
      have e := (orthMat_iff _ _).mp m _ (s.remaining_send h (vecMulVec x y))
      rw [mul_vecMulVec,pairing_outer,dotProduct_comm] at e
      exact e
    exact ann_iff.mpr fun _ h => k h
  have low : C.rank ≤ 1 := by
    rw [← dimCols]
    have j := ann_dim (carrier L)
    exact (Submodule.finrank_mono sub).trans ((show ∀ z w : ℕ, 3 ≤ z → z+w = 4 → w ≤ 1 by intros; omega) _ _ l j)
  obtain ⟨c,h,u⟩ : ∃ c ∈ cols C, c ≠ 0 := by
    by_contra! bad
    exact n (cols_zero bad)
  obtain ⟨v,rfl⟩ := low_collinear low h u
  refine ⟨⟨c,v,u,fun q => n (by rw [q,vecMulVec_zero]),?_⟩⟩
  intro M a
  have z := (orthMat_iff _ _).mp m M a
  rwa [pairing_swap,pairing_outer] at z

namespace Face
variable (p : Face s)

theorem row_zero {M : Mat4} (h : M ∈ untouched r s.rest) : vecMul p.c M = 0 := by
  obtain ⟨w,e⟩ := normalized_dot p.nv
  apply dot_tests
  intro u
  have l := p.cut _ (s.remaining_send h (vecMulVec u w))
  rwa [mul_vecMulVec,outer_apply,dotProduct_comm w p.v,e,one_smul,dotProduct_mulVec,
    dotProduct_comm] at l

theorem controls (t : Trial r s) (e : Eligible (entries r.A) (entries r.N)) {M : Mat4}
    (a : r.A M = 0) (n : r.N M = 0) (h : vecMul p.c M = 0) :
    M ∈ untouched r s.rest := by
  let L := (atRow p.c).comp r.adjust
  have k : LinearMap.ker s.signals ≤ LinearMap.ker L :=
    fun _ m => p.row_zero (s.dark t.g.cov m)
  have x := s.signals.finrank_range_add_finrank_ker
  have y := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (r.eligible_slice e p.nc),finrank_top,dimV] at y
  have d := s.four t.ready t.circuit
  unfold rk at d
  have z : LinearMap.ker s.signals = LinearMap.ker L :=
    Submodule.eq_of_le_of_finrank_le k (by omega)
  have am : r.adjust M = M := by rw [adjust_eq,a,n,zero_smul,zero_smul,sub_zero,sub_zero]
  have l : M ∈ LinearMap.ker L := by
    change vecMul p.c (r.adjust M) = 0
    rwa [am]
  exact am ▸ s.dark t.g.cov (LinearMap.mem_ker.mp (z.ge l))

end Face

end Rank41.Extra

#print axioms Rank41.Extra.Split.face
#print axioms Rank41.Extra.Face.controls
