import NoBlock
import Lower38

/-! # A vanishing observation gives a single operator on rows -/

noncomputable section
namespace Rank41.Radial
open Module Matrix Rank41.Incidence
variable {n : ℕ} (r : Radial n)


open Pencil

def Available (a : V) := ∀ b : V, ∃ M : Mat4, Respects r.F r.X M ∧
  ∀ B : Mat4, vecMul r.y B = 0 → M * B = vecMulVec a (vecMul b B)

theorem available_rows (ha : r.Available r.d)
    (empty : finrank ℂ (LinearMap.range r.observed) = 0) :
    ∃ Z : Module.End ℂ V, ∀ (B C : Mat4), send r.F r.X C = send r.F r.P B →
      ∀ b, vecMul b C = Z (vecMul b B) := by
  obtain ⟨L,hL⟩ := (testOut r.F r.I).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (test_surjective _ _ r.fills))
  let R := L.comp (LinearMap.inl ℂ Mat4 (↥r.I → ℂ))
  let T := (probe r.obs).comp (r.decode r.P)
  refine ⟨T.comp (R.comp (rowOuter r.d)),?_⟩
  intro B C eq b
  obtain ⟨M,h,p⟩ := ha b
  obtain ⟨a,c⟩ := r.pair_rows eq
  let w := send r.F M B
  have e : testOut r.F r.I w = (vecMulVec r.d (vecMul b B),0) := by
    apply Prod.ext
    · exact (recover _ r.correct _ _).trans (p B a)
    funext i
    exact (show r.F.left i M * r.F.right i B = 0 by
      rw [h i (r.silent _ i.property),zero_mul])
  have k : w - R (vecMulVec r.d (vecMul b B)) ∈ r.S := by
    rw [S,outKer,LinearMap.mem_ker,map_sub,e,sub_eq_zero]
    exact (LinearMap.congr_fun hL _).symm
  have hit : T (w - R (vecMulVec r.d (vecMul b B))) ∈ LinearMap.range r.observed :=
    ⟨⟨_,(r.J_mem _).mpr ⟨_,k,rfl⟩⟩,rfl⟩
  rw [Submodule.finrank_eq_zero.mp empty,Submodule.mem_bot,map_sub,sub_eq_zero] at hit
  change vecMul b C = T (R (vecMulVec r.d (vecMul b B)))
  rw [← hit,show T w = probe r.obs (r.decode r.P (send r.F M B)) from rfl,
    r.exchange_pair eq M h,p C c,probe_outer,show r.obs r.d = 1 from r.g.ad,one_smul]

theorem zero_observed (ha : r.Available r.d)
    (empty : finrank ℂ (LinearMap.range r.observed) = 0) :
    finrank ℂ r.pairSpace ≤ 9 := by
  by_contra! large
  obtain ⟨Z,p⟩ := r.available_rows ha empty
  obtain ⟨μ,m⟩ := Z.exists_eigenvalue
  obtain ⟨w,hw⟩ := m.exists_hasEigenvector
  obtain ⟨z,hz,hn⟩ := large_meets_line r.g.toFrame.right_ne _ r.pair_le large hw.2
  obtain ⟨C,e⟩ := (r.pair_mem _).mp hz
  have same : C = μ • vecMulVec z w := by
    apply Matrix.vecMul_injective
    funext a
    dsimp only
    rw [p _ _ e,vecMul_vecMulVec,map_smul,hw.apply_eq_smul,vecMul_smul,
      vecMul_vecMulVec,smul_comm]
  rw [same,map_smul] at e
  exact no_scalar r.correct r.g.detects r.pure.independent _ hn μ e.symm

theorem active_thirty_four (o : r.OpenReads) (ha : r.Available r.d) :
    r.I.card + 34 ≤ n := by
  have a := r.dim_pair_le
  have b := r.dimJ
  have c := r.dim_D
  have d := r.quotient_dim
  have e := r.commutator_bound
  have f := r.dim_E_D
  have j := r.dim_E_J
  have u := r.zero_observed ha
  have m := r.dim_vertical
  have v : finrank ℂ r.H ≤ 4 := r.H.finrank_le.trans dimV.le
  have p (g : finrank ℂ r.E ≤ finrank ℂ r.H) := r.graph_cap (r.graph_if_equal g)
  have q (g : finrank ℂ r.E ≤ finrank ℂ r.H) := r.no_block o (r.graph_if_equal g)
  omega

end Rank41.Radial

#print axioms Rank41.Radial.active_thirty_four
