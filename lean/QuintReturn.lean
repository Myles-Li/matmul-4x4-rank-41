import QuintTriple

/-! # Exclusion of a returning word supported on three groups -/

noncomputable section
namespace Rank41.Radial.Quint
open Module Matrix Rank41.Incidence Restriction Pencil
open CoefficientRankSum RectangularCompletion

variable {r s : Radial 40}

open Twv


variable {f : Fin 3 → ℂ} {B M : Mat4}

theorem from_ratio (w : ∀ i ∉ r.I, r.F.right i M = r.ratio i * r.F.right i B) :
    send r.F r.X M = send r.F r.P B := by
  funext i
  rw [send_apply,send_apply]
  by_cases n : i ∈ r.I
  · rw [r.g.pure_respects r.pure i (r.silent i n),r.silent i n,zero_mul,zero_mul]
  rw [w i n,ratio,← mul_assoc,mul_div_cancel₀ _ (r.active_nonzero i n)]

theorem fixed_pair (h : Function.Injective f) : r.y ∈ tripleWalls r.F (mask r f) := by
  intro D E t
  let a := f 0
  let b := f 1
  let c := f 2
  let L := (c - a) • D
  let R := (c - b) • E
  have w : send r.F r.X (b • L - a • R) = send r.F r.P (L - R) := by
    apply from_ratio
    intro i n
    simp only [L,R,map_smul,map_sub,smul_eq_mul]
    rcases t i n with ⟨m,e⟩|⟨m,e⟩|⟨m,e⟩|⟨j,k⟩
    · rw [show r.ratio i = a from (r.cohort_mem.mp m).2,e];ring
    · rw [show r.ratio i = b from (r.cohort_mem.mp m).2,e];ring
    · rw [show r.ratio i = c from (r.cohort_mem.mp m).2,e];ring
    rw [j,k];ring
  obtain ⟨p,q⟩ := r.pair_rows w
  rw [vecMul_sub,sub_eq_zero] at p
  rw [vecMul_sub,vecMul_smul,p,← vecMul_smul,← vecMul_sub,← sub_smul,vecMul_smul] at q
  have u := (smul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr (show b ≠ a from h.ne (by decide)))
  have v := p.trans u
  unfold R at u
  unfold L at v
  rw [vecMul_smul] at u v
  exact ⟨(smul_eq_zero.mp v).resolve_left (sub_ne_zero.mpr (show c ≠ a from h.ne (by decide))),
    (smul_eq_zero.mp u).resolve_left (sub_ne_zero.mpr (show c ≠ b from h.ne (by decide)))⟩

theorem no_return (o : Outside (tripleWalls r.F) r.y) (h : Function.Injective f)
    (w : record r M = r.scale r.P (record r B))
    (p : ∀ i ∉ band r f, record r B i = 0) : B = 0 := by
  have e (i) (n : i ∉ r.I) : r.F.right i M = r.ratio i * r.F.right i B := by
    rw [← record_on M n,w,scale_apply,record_on B n]
    rfl
  have t := normalize h e p
  have g (z : V) : z ∈ tripleWalls r.F (mask r f) :=
    (o _ (fixed_pair h)).ge Submodule.mem_top
  have k (z : V) := g z _ _ t
  have l : difference B M (f 0) (f 2) = 0 :=
    Matrix.vecMul_injective (funext fun z => (k z).1.trans (vecMul_zero _).symm)
  have j : difference B M (f 1) (f 2) = 0 :=
    Matrix.vecMul_injective (funext fun z => (k z).2.trans (vecMul_zero _).symm)
  have d (i : Fin 3) (n : (2 : Fin 3) ≠ i) (q : difference B M (f i) (f 2) = 0) :
      M = f i • B :=
    sub_eq_zero.mp ((smul_eq_zero.mp q).resolve_left (inv_ne_zero (sub_ne_zero.mpr (h.ne n))))
  have a := sub_eq_zero.mpr ((d 0 (by decide) l).symm.trans (d 1 (by decide) j))
  rw [← sub_smul] at a
  exact (smul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr (h.ne (by decide)))

end Rank41.Radial.Quint

#print axioms Rank41.Radial.Quint.fixed_pair
#print axioms Rank41.Radial.Quint.no_return
