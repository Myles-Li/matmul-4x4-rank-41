import LiveKernel
import SixSurface

/-! # Excluding a column-preserving pair in a small simultaneous kernel -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)

open Restriction Pencil


open scoped Classical

variable {z : perp r.y} {u v : V}

noncomputable def missing (z : perp r.y) (u : V) :=
  Finset.univ.filter (fun i => r.F.right i (vecMulVec z.val u) = 0 ∧ i ∉ r.I)

theorem missing_iff (i : Fin n) :
    i ∈ r.missing z u ↔ r.F.right i (vecMulVec z.val u) = 0 ∧ i ∉ r.I := by
  simp [missing]

theorem missing_word (B : Mat4) (M : Mat4)
    (a : send r.F r.X B = send r.F M (vecMulVec z.val u)) :
    B ∈ freeInputs r.F (r.missing z u) := by
  intro i h
  obtain ⟨m,s⟩ := (r.missing_iff i).mp h
  have t := congrFun a i
  rw [send_apply,send_apply,m,mul_zero] at t
  exact (mul_eq_zero.mp t).resolve_left (fun e => s ((mem_zeros _ i).mpr e))

theorem two_in_fiber (nz : z ≠ 0) (nu : u ≠ 0) (al : r.Aligned z u v) :
    2 ≤ finrank ℂ (fiber (freeInputs r.F (r.missing z u)) z.val) := by
  let T := fiber (freeInputs r.F (r.missing z u)) z.val
  have a : u ∈ T := fun i h => ((r.missing_iff i).mp h).1
  have b : v ∈ T := r.missing_word _ _ al
  have l : ray u ≤ T := (Submodule.span_singleton_le_iff_mem _ _).mpr a
  have q : ray u < T := by
    apply lt_of_le_of_ne l
    intro e
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp (show v ∈ ray u from e.ge b)
    unfold Aligned at al
    rw [vecMulVec_smul,map_smul] at al
    exact no_scalar r.correct r.g.detects r.pure.independent _
      (vecMulVec_ne_zero (fun e => nz (Subtype.ext e)) nu) t al.symm
  have w := Submodule.finrank_lt_finrank_of_lt q
  rw [show finrank ℂ (ray u) = 1 from finrank_span_singleton nu] at w
  exact w

theorem aligned_limit (o : r.Regular) (size : n ≤ 40) (c : r.Covered)
    (nz : z ≠ 0) (nu : u ≠ 0) (al : r.Aligned z u v) (small : finrank ℂ r.simult ≤ 15) :
    n = 40 ∧ finrank ℂ r.simult = 15 ∧ Thirty := by
  have g := r.graph_size c al
  have l : 7 ≤ finrank ℂ (r.Γ z u) := by omega
  let U := LinearMap.range (r.firstOf z u)
  have dim : finrank ℂ U = finrank ℂ (r.Γ z u) := LinearMap.finrank_range_of_inj (r.first_inj z u)
  obtain ⟨L,hL⟩ := (send r.F r.X).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr r.xinj)
  let H := L.comp (pack r.F (vecMulVec z.val u))
  have act (x : r.Γ z u) : H (r.firstOf z u x) = r.secondOf z u x := by
    change L (send r.F (r.firstOf z u x) (vecMulVec z.val u)) = _
    rw [r.word_eq]
    exact LinearMap.congr_fun hL _
  suffices a : n = 40 ∧ finrank ℂ U = 7 ∧ Thirty from ⟨a.1,by omega,a.2.2⟩
  apply r.support_kernel o size (r.missing z u) U.subtype (H.domRestrict U)
    U.subtype_injective _ nz
  · rintro ⟨_,x,rfl⟩
    exact kill_z x.val.1
  · rintro ⟨_,x,rfl⟩
    change vecMul r.y (H (r.firstOf z u x)) = 0
    rw [act]
    exact x.val.2.property
  · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    change r.firstOf z u x * H (r.firstOf z u y) =
      r.firstOf z u y * H (r.firstOf z u x)
    rw [act,act,r.crosses]
  · exact r.two_in_fiber nz nu al
  · rintro ⟨_,x,rfl⟩
    change H (r.firstOf z u x) ∈ _
    rw [act]
    exact r.missing_word _ _ (r.word_eq z u x).symm
  · rintro ⟨_,x,rfl⟩ hx i hi
    have w := r.word_eq z u x
    rw [(act x).symm.trans hx,map_zero] at w
    by_cases e : i ∈ r.I
    · exact loses x.val.1 _ (r.silent i e)
    exact (mul_eq_zero.mp (congrFun w i)).resolve_right
      (fun t => hi ((r.missing_iff i).mpr ⟨t,e⟩))
  · exact l.trans dim.ge
  · rintro ⟨_,x,rfl⟩
    exact loses x.val.1

end Rank41.Radial

#print axioms Rank41.Radial.aligned_limit
