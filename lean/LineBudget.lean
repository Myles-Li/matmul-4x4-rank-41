import ElevenInputs

/-! # The cost of projecting reads away from a line -/

noncomputable section
namespace Rank41.Restriction
open Module Matrix Rank41.Incidence

open CoefficientRankSum RectangularCompletion


variable {ι : Type} [Fintype ι] {F : Square ℂ ι} {D H : Submodule ℂ V}

variable [DecidableEq ι]

theorem line_budget (h : Correct F) (n : Fintype.card ι ≤ 40) (s : Finset ι)
    (d : finrank ℂ D = 3) (a : rk (visible F D s) ≤ 2) :
    s.card ≤ 8 + rk (visible F D s) ∧ (rk (visible F D s) = 0 → s.card ≤ 7) := by
  obtain ⟨i,j,L,R,g,f,_,_,l,r⟩ := two_crops h D s
  have m := ann_dim D
  have one : finrank ℂ (ann D) = 1 := by omega
  have b := on_line f one (iso_le _ _ _)
  have p := ten_cost g d (iso_le _ _ _)
  have q := eleven_cost g d (iso_le _ _ _)
  have t := twelve_cost g d (iso_le _ _ _)
  rw [Fintype.card_fin] at b p q t
  have x := isolated_dim F D s
  have y := isolated_dim F.transpose (ann D) sᶜ
  rw [d] at x
  rw [one] at y
  have z := s.card_compl_add_card
  omega

theorem original_plane (h : Correct F) (n : Fintype.card ι ≤ 40) (s : Finset ι)
    (p : finrank ℂ H = 2) (inside : ∀ i ∈ s, F.output i ∈ columnsIn H) :
    s.card ≤ 8 := by
  apply plane_cap (reflect F).transpose H (transpose_correct (reflect_correct F h)) n s p
  intro i hi
  have eq : first (reflect F).transpose i = (F.output i).transpose := by
    ext a b
    change pairing (F.output i) (Matrix.single a b 1).transpose = _
    rw [transpose_single,pairing_single,mul_one,transpose_apply]
  rw [eq,rowSpace,transpose_transpose]
  exact (columnsIn_iff _ _).mp (inside i hi)

omit [DecidableEq ι] in
theorem slice_outputs {v : V} (h : Correct F) (nv : v ≠ 0) (s : Finset ι)
    (supp : ∀ i ∉ s, ∀ u ∈ H, F.left i (vecMulVec u v) = 0) :
    columnsIn H ≤ LinearMap.range (out (retain F s)) := by
  obtain ⟨b,hb⟩ := normalized_dot nv
  let R := LinearMap.range (out (retain F s))
  have a (u : V) (hu : u ∈ H) (w : V) : vecMulVec u w ∈ R := by
    refine ⟨send (retain F s) (vecMulVec u v) (vecMulVec b w),?_⟩
    change (retain F s).eval _ _ = _
    rw [retain_eval F h _ _ _ (fun i hi => Or.inl (supp i hi u hu)),vecMulVec_mul,
      vecMul_vecMulVec,hb,one_smul]
  intro M m
  have eq : M = ∑ i : Fin 4, vecMulVec (M *ᵥ Pi.single i 1) (Pi.single i 1) := by
    ext i j
    simp [Matrix.sum_apply,vecMulVec_apply,Pi.single_apply]
  rw [eq]
  exact R.sum_mem (fun i _ => a _ (m _) _)

omit [DecidableEq ι] in
theorem slice_zeros {v : V} {u : V} (h : Correct F) (s : Finset ι)
    (supp : ∀ i ∉ s, F.left i (vecMulVec u v) = 0)
    (live : ∀ i ∈ s, F.left i (vecMulVec u v) ≠ 0) :
    rk (out (retain F s)) + rk (visible F (perp v) s) ≤ s.card := by
  let P := retain F s
  let L := (send P (vecMulVec u v)).domRestrict (columnsIn (perp v))
  have k : rk (visible F (perp v) s) ≤ rk L := by
    apply rk_mono
    intro B e
    funext i
    exact (mul_eq_zero.mp (congrFun e i)).resolve_left (live i i.property)
  have u' : LinearMap.range L ≤ LinearMap.ker (out P) := by
    rintro _ ⟨B,rfl⟩
    change (retain F s).eval (vecMulVec u v) B.val = 0
    rw [retain_eval F h _ _ _ (fun i hi => Or.inl (supp i hi)),vecMulVec_mul]
    have j : vecMul v B.val = 0 := by
      apply dot_tests
      intro w
      rw [dotProduct_comm,← dotProduct_mulVec]
      exact B.property w
    rw [j,vecMulVec_zero]
  have a := (out P).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_coe] at a
  exact (Nat.add_le_add_left (k.trans (Submodule.finrank_mono u')) _).trans_eq a

end Rank41.Restriction

#print axioms Rank41.Restriction.line_budget
#print axioms Rank41.Restriction.slice_zeros
